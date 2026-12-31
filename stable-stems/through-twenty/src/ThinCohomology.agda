{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThinCohomology where

-- A mod-two cohomology group with at most one nonzero class.
-- Thinness descends across a map with a cohomology gap in its fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.Fin.Base
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (HⁿSⁿ-raw≃G)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (suspension-zero)
import HopfInvariantOne.Geometry.CofiberBottomGenerator as Bottom
import FiberGap
open FiberGap.With ℤ/2

H : ℕ → Pointed₀ → Type₀
H n X = coHomRed n ℤ/2 X
Thin : {Z : Type₀} → Z → Type₀
Thin {Z} z = (x y : Z) → T.∥ (x ≡ z) ⊎ ((y ≡ z) ⊎ (x ≡ y)) ∥₁

suspend : (n : ℕ) (X : Pointed₀) → Thin (0ₕ∙ n {G = ℤ/2} {A = X}) →
  Thin (0ₕ∙ (suc n) {G = ℤ/2} {A = Susp∙ (typ X)})
suspend n X b x y = T.map (Sum.rec (λ p → inl (zero x p))
  (Sum.rec (λ p → inr (inl (zero y p))) (λ p →
    inr (inr (sym (secEq e x) ∙ cong (fst e) p ∙ secEq e y)))))
  (b (invEq e x) (invEq e y))
  where
  e = cup-suspension-red-equivalence {A = X} n
  zero : (w : _) → invEq e w ≡ 0ₕ∙ n → w ≡ 0ₕ∙ (suc n)
  zero w q = sym (secEq e w) ∙ cong (fst e) q ∙ suspension-zero X n

module At (m : ℕ) where
  d = 2 + m
  Raw : Type₀ → Type₀
  Raw X = Thin {Z = X → K d} (λ _ → o d)

  private module U = Bottom.Sphere m
  E = EM∙ ℤ/2 d
  c = const∙ (S₊∙ d) E
  test : {A : Type₀} → A ≃ Cubical.Data.Fin.Base.Fin 2 → (a b : A) → Dec (a ≡ b)
  test e a b with discreteFin (fst e a) (fst e b)
  ... | yes p = yes (isoFunInjective (equivToIso e) a b p)
  ... | no p = no (λ h → p (cong (fst e) h))
  abstract
    read : (u : S₊∙ d →∙ E) → (u ≡ c) ⊎ (u ≡ U.P.I.fundamental)
    read u = decide (test (HⁿSⁿ-raw≃G ℤ/2 d) u c)
      where
      decide : Dec (u ≡ c) → (u ≡ c) ⊎ (u ≡ U.P.I.fundamental)
      decide (yes p) = inl p
      decide (no p) = inr (U.nonnull-is-generator u p)

  abstract
    sphere : Raw (S₊ d)
    sphere x y = T.map2 (λ p q → Sum.rec (λ h → inl (cong fst h))
      (λ h → inr (Sum.rec (λ t → inl (cong fst t)) (λ t → inr (cong fst (h ∙ sym t))) (read (y , q))))
      (read (x , p))) (paths (suc m) _) (paths (suc m) _)

    along : {A B : Type₀} (f : A → B) → isConnectedFun (suc d) f → Raw A → Raw B
    along {B = B} f conn small u v = T.map (Sum.rec (λ p → inl (reflect u (λ _ → o d) p))
      (Sum.rec (λ p → inr (inl (reflect v (λ _ → o d) p))) (λ p → inr (inr (reflect u v p)))))
      (small (u ∘ f) (v ∘ f))
      where
      reflect : (x y : B → K d) → x ∘ f ≡ y ∘ f → x ≡ y
      reflect x y h = funExt (Iso.inv (elim.isIsoPrecompose f (suc d)
        (λ b → (x b ≡ y b) , isOfHLevelPath' (suc d) (hLevelEM ℤ/2 d) _ _) conn) (funExt⁻ h))

    point : (A : Pointed₀) → Raw (typ A) → Thin (0ₕ∙ d {G = ℤ/2} {A = A})
    point A small = ST.elim2 (λ _ _ → isProp→isSet T.squash₁) λ f g →
      T.map (Sum.rec (λ p → inl (eq f _ p))
        (Sum.rec (λ p → inr (inl (eq g _ p))) (λ p → inr (inr (eq f g p)))))
        (small (fst f) (fst g))
      where
      eq : (f g : A →∙ E) → fst f ≡ fst g → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
      eq f g p = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) p)

  module Along {X Y : Pointed₀} (f : X →∙ Y) (k r : ℕ) (size : 2 + d ≡ k + r)
    (base : isConnected (suc k) (typ Y)) (conn : isConnectedFun r (fst f))
    (small : Gap d (typ (fiber∙ f))) where
    private module D = Descent f d k r size base conn small
    abstract
      descend : Raw (typ Y) → Raw (typ X)
      descend thin u v = T.rec2 T.squash₁ (λ { (a , h) (b , k) →
        T.map (Sum.rec (λ t → inl (sym h ∙ cong (_∘ fst f) t))
          (Sum.rec (λ t → inr (inl (sym k ∙ cong (_∘ fst f) t)))
            (λ t → inr (inr (sym h ∙ cong (_∘ fst f) t ∙ k))))) (thin a b) })
          (D.descend u) (D.descend v)
