import RuptiCore.Extraction
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
open Std.Do
namespace StorageProof

theorem triple {T : Type} {x : RustM T} {p : T → Prop}
    (h : ⦃ ⌜True⌝ ⦄ x ⦃ ⇓ r => ⌜p r⌝ ⦄) : x ⦃ r => p r ⦄ := by
  cases x <;> simp_all [Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

@[step] theorem bytes (n : Usize) (x : U8) :
    core.array.repeat n core.U8.Insts.CoreCloneClone x ⦃ a => a = Array.repeat n x ⦄ :=
  triple (core.array.U8.repeat_spec n x)

@[step] theorem words (n : Usize) (x : U64) :
    core.array.repeat n core.U64.Insts.CoreCloneClone x ⦃ a => a = Array.repeat n x ⦄ :=
  triple (core.array.U64.repeat_spec n x)

@[step] theorem events (n : Usize) (x : event.Event) :
    core.array.repeat n event.Event.Insts.CoreCloneClone x ⦃ a => a = Array.repeat n x ⦄ := by
  apply triple
  apply core.array.repeat_spec
  intro y
  change ⦃ ⌜True⌝ ⦄ (ok y) ⦃ ⇓ r => ⌜r = y⌝ ⦄
  simp [Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

theorem defaults {T : Type} (n : Usize) (inst : CoreModels.core.default.Default T) (x : T) (h : inst.default = ok x) :
    core.Array.Insts.CoreDefaultDefault.default n inst ⦃ _ => True ⦄ := by
  unfold core.Array.Insts.CoreDefaultDefault.default
  apply spec_mono (triple (rust_primitives.slice.array_from_fn_spec n _ () ?_))
  · intros; trivial
  · intro i hi
    change ⦃ ⌜True⌝ ⦄ (do let v ← inst.default; ok (v,())) ⦃ ⇓ r => ⌜r.2 = ()⌝ ⦄
    simp [h,Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]
end StorageProof
