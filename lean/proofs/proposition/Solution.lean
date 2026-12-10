-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Arith.Congruence.ZhangLComplexityEventualStability

open D5.S3.Arith.Congruence

private def toUpstream :
    ZhangLComplexity.Expr → KumarPengTranModularComplexity.Expr
  | .x => .x
  | .add left right => .add (toUpstream left) (toUpstream right)
  | .mul left right => .mul (toUpstream left) (toUpstream right)

private def fromUpstream :
    KumarPengTranModularComplexity.Expr → ZhangLComplexity.Expr
  | .x => .x
  | .add left right => .add (fromUpstream left) (fromUpstream right)
  | .mul left right => .mul (fromUpstream left) (fromUpstream right)

private theorem toUpstream_spec (l : ℕ) (e : ZhangLComplexity.Expr) :
    (toUpstream e).leaves = e.leaves ∧
      ZhangLComplexityEventualStability.value l (toUpstream e) =
        ZhangLComplexity.value l e := by
  induction e with
  | x => exact ⟨rfl, rfl⟩
  | add left right hleft hright =>
      simpa only [toUpstream, ZhangLComplexity.Expr.leaves,
        KumarPengTranModularComplexity.Expr.leaves, ZhangLComplexity.value,
        ZhangLComplexityEventualStability.value] using
        And.intro (congrArg₂ Nat.add hleft.1 hright.1) (congrArg₂ Nat.add hleft.2 hright.2)
  | mul left right hleft hright =>
      simpa only [toUpstream, ZhangLComplexity.Expr.leaves,
        KumarPengTranModularComplexity.Expr.leaves, ZhangLComplexity.value,
        ZhangLComplexityEventualStability.value] using
        And.intro (congrArg₂ Nat.add hleft.1 hright.1) (congrArg₂ Nat.mul hleft.2 hright.2)

private theorem fromUpstream_spec (l : ℕ) (e : KumarPengTranModularComplexity.Expr) :
    (fromUpstream e).leaves = e.leaves ∧
      ZhangLComplexity.value l (fromUpstream e) =
        ZhangLComplexityEventualStability.value l e := by
  induction e with
  | x => exact ⟨rfl, rfl⟩
  | add left right hleft hright =>
      simpa only [fromUpstream, ZhangLComplexity.Expr.leaves,
        KumarPengTranModularComplexity.Expr.leaves, ZhangLComplexity.value,
        ZhangLComplexityEventualStability.value] using
        And.intro (congrArg₂ Nat.add hleft.1 hright.1) (congrArg₂ Nat.add hleft.2 hright.2)
  | mul left right hleft hright =>
      simpa only [fromUpstream, ZhangLComplexity.Expr.leaves,
        KumarPengTranModularComplexity.Expr.leaves, ZhangLComplexity.value,
        ZhangLComplexityEventualStability.value] using
        And.intro (congrArg₂ Nat.add hleft.1 hright.1) (congrArg₂ Nat.mul hleft.2 hright.2)

private theorem zhangComplexity_eq (l n : ℕ) :
    ZhangLComplexity.complexity l n = ZhangLComplexityEventualStability.complexity l n := by
  unfold ZhangLComplexity.complexity ZhangLComplexityEventualStability.complexity
  apply congrArg (fun counts : Set ℕ => sInf counts)
  ext k
  constructor
  · rintro ⟨e, hleaves, hvalue⟩
    obtain ⟨hleaves', hvalue'⟩ := toUpstream_spec l e
    exact ⟨toUpstream e, hleaves'.trans hleaves, hvalue'.trans hvalue⟩
  · rintro ⟨e, hleaves, hvalue⟩
    obtain ⟨hleaves', hvalue'⟩ := fromUpstream_spec l e
    exact ⟨fromUpstream e, hleaves'.trans hleaves, hvalue'.trans hvalue⟩

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, ZhangLComplexityEventualStability.claim,
    ZhangLComplexity.stableSet, ZhangLComplexityEventualStability.A,
    Set.mem_setOf_eq, zhangComplexity_eq] using ZhangLComplexityEventualStability.result
