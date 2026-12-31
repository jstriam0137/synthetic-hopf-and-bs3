{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleBoundary where

-- Precomposing a representative of the boundary, after adjunction,
-- tests for a lift along the twice-looped map.
open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
open import LowMooreAdjoint using (S; up; down; cancel; up-zero)
open import LoopSquareNatural using (lower; loop-ext)
import LoopFibreClasses as F
open ST using (∣_∣₂)

module _ {X Y Z : Pointed₀} where
  abstract
    raise : (f : X →∙ Y) (g : Z →∙ Ω X) → up (Ω→ f ∘∙ g) ≡ f ∘∙ up g
    raise f g = cong up (cong (Ω→ f ∘∙_) (sym (Iso.ret ΩSuspAdjointIso g))
      ∙ sym (lower f (up g))) ∙ cancel _

    lift : (f : X →∙ Y) (g : Z →∙ Ω X)
      → ∣ Ω→ f ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ Σ[ w ∈ (Z →∙ Ω (fiber∙ f)) ] ∣ Ω→ (projection f) ∘∙ w ∣₂ ≡ ∣ g ∣₂ ∥₁
    lift f g p = T.map (λ { (w , q) → down w , cong ∣_∣₂ (sym (lower (projection f) w))
      ∙ cong (ST.map down) q ∙ cong ∣_∣₂ (Iso.ret ΩSuspAdjointIso g) })
      (F.put f (up g) (cong ∣_∣₂ (sym (raise f g)) ∙ cong (ST.map up) p ∙ cong ∣_∣₂ up-zero))

module Over {X Y A B : Pointed₀} (h : X →∙ Y) (j : A →∙ fiber∙ h)
  (e : B →∙ Ω Y) (v : B →∙ A) (mark : ∣ j ∘∙ v ∣₂ ≡ ∣ boundary h ∘∙ e ∣₂)
  {Z : Pointed₀} (s : Z →∙ Ω B) where
  r = Ω→ e ∘∙ s
  b = Ω→ v ∘∙ s
  Lifts = T.∥ Σ[ x ∈ (Z →∙ Ω (Ω X)) ] ∣ Ω→ (Ω→ h) ∘∙ x ∣₂ ≡ ∣ r ∣₂ ∥₁

  private
    abstract
      square : ∣ Ω→ j ∘∙ b ∣₂ ≡ ∣ Ω→ (boundary h) ∘∙ r ∣₂
      square = cong ∣_∣₂ (sym (∘∙-assoc (Ω→ j) (Ω→ v) s) ∙ cong (_∘∙ s) (sym (Ω→∘∙ j v)))
        ∙ cong (ST.map (λ f → Ω→ f ∘∙ s)) mark
        ∙ cong ∣_∣₂ (cong (_∘∙ s) (Ω→∘∙ (boundary h) e) ∙ ∘∙-assoc (Ω→ (boundary h)) (Ω→ e) s)
      vanishes : (x : Z →∙ Ω (Ω X)) →
        Ω→ (boundary h) ∘∙ (Ω→ (Ω→ h) ∘∙ x) ≡ const∙ _ _
      vanishes x = sym (∘∙-assoc (Ω→ (boundary h)) (Ω→ (Ω→ h)) x)
        ∙ cong (_∘∙ x) (sym (Ω→∘∙ (boundary h) (Ω→ h)) ∙ cong Ω→ (F.kills h))
        ∙ loop-ext (λ _ → snd (Ω→ (const∙ (Ω X) (fiber∙ h))))

  abstract
    obstruction : Lifts → ∣ Ω→ j ∘∙ b ∣₂ ≡ ∣ const∙ _ _ ∣₂
    obstruction = T.rec (ST.squash₂ _ _) λ { (x , q) → square
      ∙ cong (ST.map (Ω→ (boundary h) ∘∙_)) (sym q) ∙ cong ∣_∣₂ (vanishes x) }

    solution : ∣ Ω→ j ∘∙ b ∣₂ ≡ ∣ const∙ _ _ ∣₂ → Lifts
    solution p = T.map (λ { (x , q) → down x , cong ∣_∣₂ (sym (lower (Ω→ h) x))
      ∙ cong (ST.map down) q ∙ cong ∣_∣₂ (Iso.ret ΩSuspAdjointIso r) })
      (F.hit h (up r) (cong ∣_∣₂ (sym (raise (boundary h) r))
      ∙ cong (ST.map up) (sym square ∙ p) ∙ cong ∣_∣₂ up-zero))
