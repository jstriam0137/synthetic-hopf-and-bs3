{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleLoopColumn where

-- For a 24-cell on S¹², the only possible class in degree 22
-- of the double loop space comes by pullback from the looped
-- quotient. In particular any nonzero class generates this group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoFunInjective)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp∙; toSusp; toSuspPointed)
open import Cubical.HITs.Pushout.Properties using (Iso-cofibInr-Susp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (HⁿSⁿ-raw≃G)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (suspension-zero)
import HopfInvariantOne.Geometry.CofiberBottomGenerator as Bottom
import FiberGap
import DoubleLoopGap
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

private
  Raw : Type₀ → Type₀
  Raw X = Thin {Z = X → K 22} (λ _ → o 22)

  module U = Bottom.Sphere 20
  E = EM∙ ℤ/2 22
  c = const∙ (S₊∙ 22) E
  test : {A : Type₀} → A ≃ Cubical.Data.Fin.Base.Fin 2 → (a b : A) → Dec (a ≡ b)
  test e a b with discreteFin (fst e a) (fst e b)
  ... | yes p = yes (isoFunInjective (equivToIso e) a b p)
  ... | no p = no (λ h → p (cong (fst e) h))
  abstract
    read : (u : S₊∙ 22 →∙ E) → (u ≡ c) ⊎ (u ≡ U.P.I.fundamental)
    read u = decide (test (HⁿSⁿ-raw≃G ℤ/2 22) u c)
      where
      decide : Dec (u ≡ c) → (u ≡ c) ⊎ (u ≡ U.P.I.fundamental)
      decide (yes p) = inl p
      decide (no p) = inr (U.nonnull-is-generator u p)

  abstract
    sphere : Raw (S₊ 22)
    sphere x y = T.map2 (λ p q → Sum.rec (λ h → inl (cong fst h))
      (λ h → inr (Sum.rec (λ t → inl (cong fst t)) (λ t → inr (cong fst (h ∙ sym t))) (read (y , q))))
      (read (x , p))) (paths 21 _) (paths 21 _)

    along : {A B : Type₀} (f : A → B) → isConnectedFun 23 f → Raw A → Raw B
    along {B = B} f conn small u v = T.map (Sum.rec (λ p → inl (reflect u (λ _ → o 22) p))
      (Sum.rec (λ p → inr (inl (reflect v (λ _ → o 22) p))) (λ p → inr (inr (reflect u v p)))))
      (small (u ∘ f) (v ∘ f))
      where
      reflect : (x y : B → K 22) → x ∘ f ≡ y ∘ f → x ≡ y
      reflect x y h = funExt (Iso.inv (elim.isIsoPrecompose f 23
        (λ b → (x b ≡ y b) , isOfHLevelPath' 23 (hLevelEM ℤ/2 22) _ _) conn) (funExt⁻ h))

    top : Raw (typ (Ω (Ω (S₊∙ 24))))
    top = along (fst (Ω→ (toSuspPointed (S₊∙ 23)))) (isConnectedFun≤ 23 45 _ (22 , refl)
      (isConnectedΩ^→ 45 1 (toSuspPointed (S₊∙ 23)) (isConnectedσ 22 {A = S₊∙ 23} (sphereConnected 23))))
      (along (toSusp (S₊∙ 22)) (isConnectedFun≤ 23 44 _ (21 , refl)
        (isConnectedσ 21 {A = S₊∙ 22} (sphereConnected 22))) sphere)

    point : (A : Pointed₀) → Raw (typ A) → Thin (0ₕ∙ 22 {G = ℤ/2} {A = A})
    point A small = ST.elim2 (λ _ _ → isProp→isSet T.squash₁) λ f g →
      T.map (Sum.rec (λ p → inl (eq f _ p))
        (Sum.rec (λ p → inr (inl (eq g _ p))) (λ p → inr (inr (eq f g p)))))
        (small (fst f) (fst g))
      where
      eq : (f g : A →∙ E) → fst f ≡ fst g → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
      eq f g p = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 22) p)

module Attachment (w : S₊∙ 23 →∙ S₊∙ 12) where
  module C = PointedArrow w
  X = Ω (Ω C.Cofiber)
  private
    j = C.quotient
    module J = PointedArrow j
    p = J.quotient
    module Q = Cogap j
    Y = Ω (Ω J.Cofiber)
    f = Ω^→ 2 p
    high : isConnectedFun 24 (fst j)
    high = inrConnected 24 _ (fst w) (isConnected→isConnectedFun _ (sphereConnected 23))

    abstract
      small : Gap 22 (typ (fiber∙ f))
      small = by-map 22 (fst (fst e)) (isEquiv→isConnected _ (snd (fst e)) 23)
        (by-map 22 (fst (Ω^→ 2 Q.cogap)) (isConnectedFun≤ 23 33 _ (10 , refl)
          (isConnectedΩ^→ 34 2 Q.cogap (Q.Connectivity.cogap-connected 12 23 (sphereConnected 12) high)))
          DoubleLoopGap.In22.second)
        where
        e : Ω (Ω (fiber∙ p)) ≃∙ fiber∙ f
        e = loop-fiber-equivalence 2 p

      base : isConnected 23 (typ Y)
      base = isConnectedPath 23 (isConnectedPath 24 (isConnectedCofib 23 {f = fst j} high) _ _) _ _

      conn : isConnectedFun 11 (fst f)
      conn = isConnectedΩ^→ 12 2 p (inrConnected 13 _ (fst j)
        (isConnected→isConnectedFun 13 (sphereConnected 12)))

      thin : Raw (typ Y)
      thin = T.rec (isPropΠ λ _ → isPropΠ λ _ → T.squash₁) (λ p →
        subst (λ Z → Raw (typ (Ω (Ω Z)))) (sym (ua∙ {A = J.Cofiber} {B = S₊∙ 24} e p)) top) path
        where
        e : typ J.Cofiber ≃ S₊ 24
        e = isoToEquiv (Iso-cofibInr-Susp w)
        path : T.∥ fst e (pt J.Cofiber) ≡ pt (S₊∙ 24) ∥₁
        path = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
          (isConnectedSubtr 2 23 (sphereConnected 24)) _ _))

    module D = Descent f 22 13 11 refl (isConnectedSubtr 14 9 base) conn small

    abstract
      raw-thin : Raw (typ X)
      raw-thin u v = T.rec2 T.squash₁ (λ { (a , h) (b , k) →
        T.map (Sum.rec (λ t → inl (sym h ∙ cong (_∘ fst f) t))
          (Sum.rec (λ t → inr (inl (sym k ∙ cong (_∘ fst f) t)))
            (λ t → inr (inr (sym h ∙ cong (_∘ fst f) t ∙ k))))) (thin a b) })
          (D.descend u) (D.descend v)

  abstract
    loops : Thin (0ₕ∙ 22 {G = ℤ/2} {A = X})
    loops = point X raw-thin
    column : Thin (0ₕ∙ 24 {G = ℤ/2} {A = Susp∙ (typ (Susp∙ (typ X)))})
    column = suspend 23 (Susp∙ (typ X)) (suspend 22 X loops)
