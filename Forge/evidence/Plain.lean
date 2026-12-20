import Transfer.Model
import Reuse.Chain
import Reuse.Repeat
open Garden

theorem fresh_stats_4_1 (n0 : Nat) (n1 : Nat) (n2 : Nat) : Preserves validStats (times n0 (times n1 (times n2 (follow hit miss)))) :=
  (repeat_ok n0 (repeat_ok n1 (repeat_ok n2 (chain hit_ok miss_ok))))

theorem fresh_stats_5_1 (n0 : Nat) (n1 : Nat) (n2 : Nat) (n3 : Nat) : Preserves validStats (times n0 (times n1 (times n2 (times n3 (follow hit miss))))) :=
  (repeat_ok n0 (repeat_ok n1 (repeat_ok n2 (repeat_ok n3 (chain hit_ok miss_ok)))))

theorem fresh_stats_6_1 (n0 : Nat) (n1 : Nat) (n2 : Nat) (n3 : Nat) (n4 : Nat) : Preserves validStats (times n0 (times n1 (times n2 (times n3 (times n4 (follow hit miss)))))) :=
  (repeat_ok n0 (repeat_ok n1 (repeat_ok n2 (repeat_ok n3 (repeat_ok n4 (chain hit_ok miss_ok))))))

theorem fresh_stats_7_1 (n0 : Nat) (n1 : Nat) (n2 : Nat) (n3 : Nat) (n4 : Nat) (n5 : Nat) : Preserves validStats (times n0 (times n1 (times n2 (times n3 (times n4 (times n5 (follow hit miss))))))) :=
  (repeat_ok n0 (repeat_ok n1 (repeat_ok n2 (repeat_ok n3 (repeat_ok n4 (repeat_ok n5 (chain hit_ok miss_ok)))))))
