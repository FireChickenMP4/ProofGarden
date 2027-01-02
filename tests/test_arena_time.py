from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import arena_time


class TimeTest(unittest.TestCase):
    def test_balanced_positions_and_carryover(self):
        for positions in zip(*arena_time.ORDER):
            self.assertEqual("".join(sorted(positions)), "AABBCCDD")
        pairs = [a+b for line in arena_time.ORDER for a,b in zip(line,line[1:])]
        self.assertEqual(len(set(pairs)),12)
        self.assertTrue(all(pairs.count(p)==2 for p in pairs))

    def test_add_before_median(self):
        rows = [[{"key":a,"values":[[2,3,1+i,11 if i<=2 else 2]]} for a in order]
                for i,order in enumerate(arena_time.ORDER)]
        stats = arena_time.summarize(rows,1)
        self.assertEqual(stats["B"]["totalHB"]["median"],5)
        self.assertNotEqual(stats["B"]["totalNS"]["median"],
                            stats["B"]["searchNS"]["median"]+stats["B"]["auditNS"]["median"])
        rows[0].reverse()
        with self.assertRaises(ValueError):
            arena_time.summarize(rows,1)


if __name__ == "__main__":
    unittest.main()
