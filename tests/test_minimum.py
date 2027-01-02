from pathlib import Path
import json
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import compose
import lab
import planned


class CertificateTest(unittest.TestCase):
    def test_custom_examples(self):
        for s,mode,n in [
            ("frame","plain",1),
            ("loop(seq(loop(pour),loop(exchange)))","history",4),
            ("seq(seq(frame,echoList),seq(frame,echoList))","trio",5),
            ("loop(loop(loop(frame)))","all",2),
        ]:
            with self.subTest(mode=mode):
                _,actual,_,_,source = compose.check(s,mode,True)
                self.assertEqual(n,actual)
                self.assertIn("theorem custom_minimum",source)
                self.assertNotIn("import Boundary.",source)
                self.assertNotIn("native_decide",source)

    def test_different_shape_or_count_rejected(self):
        program = "seq(pour,exchange)"
        _,n,_,_,base = compose.standalone(program,"plain")
        src = compose.certificate(program,"plain",n,base)
        src += """
def incorrect_program : Tree := (r x)
#verify_plan custom_example with incorrect_program in custom_library calls 3
#verify_plan custom_example with custom_program in custom_library calls 4
"""
        with self.assertRaises(RuntimeError) as err:
            lab.execute(["lean","--stdin"],source=src)
        self.assertIn("操作树不同",str(err.exception))
        self.assertIn("实际定理调用数为 3",str(err.exception))

    def test_reject_extra_proof_argument(self):
        program = "seq(pour,exchange)"
        _,n,_,_,src = compose.standalone(program,"plain")
        src = compose.certificate(program,"plain",n,src)
        extra = """theorem extra {S : Type} {P : S → Prop} {f g : S → S}
    (_spare hf : Preserves P f) (hg : Preserves P g) : Preserves P (follow f g) :=
  chain hf hg

"""
        changed = src.replace("theorem custom_example",extra+"theorem custom_example")
        changed = changed.replace("(chain pour_ok exchange_ok)","(extra pour_ok pour_ok exchange_ok)")
        self.assertIn("(extra pour_ok",changed)
        with self.assertRaisesRegex(RuntimeError,"组合定理名称|参数数量"):
            lab.execute(["lean","--stdin"],source=changed)


class PlannedTest(unittest.TestCase):
    def test_preserve_rejected_batch(self):
        bad = [{"id":"other","events":[]}]
        with patch.object(lab,"lean",return_value=bad), patch.object(lab,"atomic") as save:
            with self.assertRaisesRegex(ValueError,"顺序"):
                planned.trial("trio",[{"id":"wanted","goal":"True"}])
            save.assert_called_once()
            path,text = save.call_args.args
            self.assertTrue(path.is_relative_to(lab.ROOT/".runs"))
            self.assertEqual(json.loads(text)["rows"],bad)

    def test_planned_search_and_replay(self):
        planned.build()
        output = lab.execute(["lean","Boundary/Reuse.lean"])
        self.assertIn("Garden.Shared.both",output)
        self.assertNotIn("sorryAx",output)
        targets = planned.items()
        indices = (0,1,255,256,257)
        saved = json.loads((planned.DATA/"results.json").read_text(encoding="utf-8"))
        planned.verify(lab.execute(["lean","--version"]).strip())
        batch = [targets[k] for k in indices]
        for mode,wanted in [("trio",[11,11,13,13,13]),("all",[7,7,10,13,13])]:
            rows,metrics = planned.trial(mode,batch)
            self.assertEqual([r["calls"] for r in metrics],wanted)
            self.assertEqual(metrics,[saved["runs"][mode][i] for i in indices])
            self.assertIn("apply Garden.echoList_ok",rows[1]["script"])
            planned.replay(mode,batch,rows,True)
            rows[0]["events"][0]["prices"] += 1
            with self.assertRaisesRegex(ValueError,"计量不一致"):
                planned.summary(mode,batch[0],rows[0])


if __name__ == "__main__":
    unittest.main()
