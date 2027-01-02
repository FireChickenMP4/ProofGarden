from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import compose


class ComposeTest(unittest.TestCase):
    def test_quantified_compact_proofs(self):
        data = compose.arena_filter.snapshot(compose.arena_report.snapshot())
        totals = compose.comparison(data, verify=True)
        self.assertEqual(totals["early"]["better"], 2)
        self.assertEqual(totals["largeFirst"], {"calls":2540,"planned":2426,"better":114})

    def test_avoid_greedy_match(self):
        costs = compose.check("loop(seq(loop(pour),loop(exchange)))", "history")
        self.assertEqual(costs[:2], (6,4))
        self.assertEqual(costs[3], "(repeat_ok n0 (packed_srxrx n2 n4 pour_ok exchange_ok))")
        self.assertNotIn("theorem packed_rsxx ", costs[4])

    def test_orientation_and_repetition(self):
        a = compose.check("seq(loop(frame),loop(echoList))","all")
        b = compose.check("seq(loop(echoList),loop(frame))","all")
        self.assertNotEqual(a[2],b[2])
        self.assertEqual(a[:2],(5,3))
        self.assertIn("frame_ok echoList_ok",a[3])
        self.assertIn("echoList_ok frame_ok",b[3])
        for code in [a[4],b[4]]:
            self.assertNotIn("import ",code)
            self.assertNotIn("sorry",code)
        self.assertEqual(compose.check("frame","history")[:2],(1,1))

    def test_reject_invalid_inputs(self):
        for text in ["seq(frame,pour)","seq(exchange)","print(pour)",
                     "loop(**kw)", "x.name", "'text'","loop(123)","loop(frame,frame)",
                     "loop("*33+"pour"+")"*33, "!"*5000]:
            with self.subTest(text=text[:20]), self.assertRaises((ValueError,SyntaxError)):
                compose.parse(text)


if __name__ == "__main__":
    unittest.main()
