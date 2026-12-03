{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderRegradedPull where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substSubst⁻)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; substℕ-coHomRed)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.IteratedStableOperationDesuspension as D
import HopfInvariantOne.Geometry.LoopedCofiberOperationLinearity as O
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

module At {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (e : Ω^→ r q ∘∙ a ≡ b ∘∙ p) where
  private
    X = cofib∙ (p .fst)
    Y = cofib∙ (q .fst)
    G : Pointed₀ → ℕ → AbGroup ℓ-zero
    G X d = coHomRedGr d ℤ/2 X
    H : Pointed₀ → ℕ → Type₀
    H X d = G X d .fst
    module Map = M.Square p q r a b e
    module Nat = O.At p q r a b e
  pull : (d : ℕ) {j : ℕ} → j ≡ r + d → AbGroupHom (G Y j) (G X d)
  pull d h = compGroupHom (GroupEquiv→GroupHom (substℕ-coHomRed {A = Y} {G = ℤ/2} h)) (Map.pull d)

  cast : {d d' j j' : ℕ} (u : d ≡ d') (v : j ≡ j') (h : j ≡ r + d) (h' : j' ≡ r + d')
    (z : H Y j) → subst (H X) u (pull d h .fst z) ≡ pull d' h' .fst (subst (H Y) v z)
  cast {d} {j = j} u v h = J (λ d' u → {j' : ℕ} (v : j ≡ j') (h' : j' ≡ r + d') (z : H Y j) →
    subst (H X) u (pull d h .fst z) ≡ pull d' h' .fst (subst (H Y) v z))
    (J (λ j' v → (h' : j' ≡ r + d) (z : H Y j) →
       subst (H X) refl (pull d h .fst z) ≡ pull d h' .fst (subst (H Y) v z))
      (λ h' z → transportRefl (pull d h .fst z) ∙ cong (λ g → pull d g .fst z) (isSetℕ _ _ h h')
        ∙ cong (pull d h' .fst) (sym (transportRefl z)))) u v

  module Action (k i : ℕ) (s : i < suc k) (θ : Op.Operations i .fst) where
    private
      module D' = D.In k i s θ
      module N = Nat.In k i s θ
      I₀ = D.in-degree r k
      O₀ = D.out-degree r k i
      low = Act.At.On.action k i s θ X .fst
      native : (t : i < suc (r + k)) (z : H Y (suc (r + k))) →
        pull (suc k + i) (sym O₀) .fst (Act.At.On.action (r + k) i t θ Y .fst z) ≡
        low (pull (suc k) (sym I₀) .fst z)
      native t z =
        cong (Map.pull (suc k + i) .fst) (cong (subst (H Y) (sym O₀))
          (cong (λ u → Act.At.On.action (r + k) i u θ Y .fst z) (isProp≤ t (D'.high r))
           ∙ cong (D'.act r Y .fst) (sym (substSubst⁻ (H Y) I₀ z))))
        ∙ N.linear (subst (H Y) (sym I₀) z)
    abstract
      linear : {m : ℕ} → r + k ≡ m → (t : i < suc m)
        (input : suc m ≡ r + suc k) (output : suc (m + i) ≡ r + (suc k + i)) (z : H Y (suc m)) →
        pull (suc k + i) output .fst (Act.At.On.action m i t θ Y .fst z) ≡ low (pull (suc k) input .fst z)
      linear = J (λ m _ → (t : i < suc m) (input : suc m ≡ r + suc k)
        (output : suc (m + i) ≡ r + (suc k + i)) (z : H Y (suc m)) →
        pull (suc k + i) output .fst (Act.At.On.action m i t θ Y .fst z) ≡ low (pull (suc k) input .fst z))
        (λ t input output z → cong (λ u → pull (suc k + i) u .fst (Act.At.On.action (r + k) i t θ Y .fst z))
           (isSetℕ _ _ output (sym O₀)) ∙ native t z
         ∙ cong (λ u → low (pull (suc k) u .fst z)) (isSetℕ _ _ (sym I₀) input))
