from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import arena
import boundary
import boundary_report as report
import lab


class BoundaryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((boundary.EVIDENCE/"results.json").read_text(encoding="utf-8"))
        cls.version = lab.execute(["lean","--version"]).strip()
        boundary.build()

    def test_report_and_matched_budgets(self):
        view = report.reader_data(self.version)
        self.assertEqual(view["groups"]["fixed"]["both"],{"solved":256,"spent":8260})
        self.assertEqual(view["groups"]["upward"]["both"],{"solved":272,"spent":8568})
        self.assertEqual(view["groups"]["fixed"]["original"]["spent"],7620)
        self.assertEqual(view["groups"]["upward"]["original"]["spent"],7956)
        self.assertEqual([(g["matcher"],g["planning"]) for g in view["groups"].values()],
                         [(53606,0),(67300,11336)])
        self.assertCountEqual(view["groups"]["upward"]["extra"],[36]*4+[39]*12)
        self.assertEqual([c["index"] for c in view["hard"]],
                         [19853,19855,19863,19867,19971,20015,22127,22915])
        levels = self.data["model"]["levels"]
        self.assertEqual(sum(x["count"] for x in levels),52465)
        self.assertEqual(max(row[1] for level in levels for row in level["histogram"]),13)
        self.assertEqual(report.cost([{"cost":42}]*16,41),{"solved":0,"spent":656})

    def test_example_across_boundary(self):
        problem = self.data["cases"][:1]
        long = self.data["example"]["fixed"]
        upward = self.data["example"]["upward"]
        self.assertEqual(boundary.search(problem,42,False),[long])
        self.assertEqual(boundary.search(problem,40,True),[upward])
        for budget in (40,41):
            row = boundary.search(problem,budget,False)[0]
            arena.compare(row,long,budget)
            self.assertTrue(row["limit"])
            self.assertFalse(row["script"])
        self.assertCountEqual(long["events"][0]["found"],upward["events"][0]["found"])
        self.assertNotEqual(long["script"][0],upward["script"][0])
        for kind in report.KINDS:
            lab.lean((boundary.EVIDENCE/(kind+".lean")).read_text(encoding="utf-8"))

    def test_changed_data_rejected(self):
        for key in ("cost","trace","total","id","example","version","planning","matcher"):
            data = deepcopy(self.data)
            if key == "cost":
                data["runs"]["upward"][-1]["cost"] += 3
            if key == "trace":
                data["runs"]["fixed"][0]["trace"] = ""
            if key == "total":
                data["model"]["levels"][8]["totals"]["minimum"] += 1
            if key == "id":
                data["cases"][0]["id"] = "tank_162"
            if key == "example":
                data["example"]["upward"]["events"][0]["planning"] += 1
            if key == "version":
                data["lean"] = "other"
            if key in ("planning","matcher"):
                data["runs"]["upward"][73][key] += 1
            with self.subTest(key=key), self.assertRaises(ValueError):
                report.verify(data,self.version)


if __name__ == "__main__":
    unittest.main()
