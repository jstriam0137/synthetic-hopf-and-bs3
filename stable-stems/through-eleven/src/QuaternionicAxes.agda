{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicAxes where

private
  module QuaternionicSplit where
    -- A splitting of the loop space of the four-sphere.
    -- Over any loop t, the paths from the boundary of u to the boundary
    -- of t are measured by their projection to the total seven-sphere.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel)
    open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (toSuspPointed)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.Homotopy.Connected
    open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
    open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
    import StemSeven.JamesFibre as J

    private
      S = S₊∙ 3
      U = Ω (S₊∙ 4)
      V = Ω (S₊∙ 7)
      unit = toSuspPointed S

      total : {A B : Type₀} (f : A → B) → Iso (Σ B (fiber f)) A
      Iso.fun (total f) (y , x , p) = x
      Iso.inv (total f) x = f x , x , refl
      Iso.sec (total f) x = refl
      Iso.ret (total f) (y , x , p) i = p i , x , λ j → p (i ∧ j)

    module At (q : J.Map) (chart : J.Chart q) where
      private
        F = fiber∙ q
        β = fst (boundary q)
        k = fst (J.On.chart q chart)

        module End (p : fst q (pt (S₊∙ 7)) ≡ pt (S₊∙ 4)) where
          endpoint : fiber β (pt (S₊∙ 7) , p) → typ V
          endpoint (u , path) = cong fst path

        project : (t : typ U) → fiber β (β t) → typ V
        project t = End.endpoint (snd q ∙ t)

        abstract
          at-zero : isEquiv (project refl)
          at-zero = subst (λ u → isEquiv (End.endpoint u)) (rUnit (snd q))
            (snd (fst (BoundaryFiber.canonical-equivalence q)))

          all : (t : typ U) → isEquiv (project t)
          all t = Tr.rec (isPropIsEquiv _) (λ e → subst (λ a → isEquiv (project a)) e at-zero)
            (fst (isConnectedPath 1 (isConnectedSubtr 2 2
              (isConnectedPath 4 (sphereConnected 4) _ _)) refl t))

          formula : (t : typ U) (v : fiber β (β t)) →
            fst v ≡ fst (Ω→ q) (project t v) ∙ t
          formula t (u , path) =
            sym (compPathl-cancel (sym (snd q)) u)
            ∙ cong (sym (snd q) ∙_) (rUnit _ ∙ sym (Square→compPath (λ i → snd (path i))))
            ∙ cong (sym (snd q) ∙_) (assoc (cong (fst q) (cong fst path)) (snd q) t)
            ∙ assoc (sym (snd q)) (cong (fst q) (cong fst path) ∙ snd q) t
            ∙ cong (_∙ t) (sym (doubleCompPath≡compPath _ _ _))

        e : (t : typ U) → fiber β (β t) ≃ typ V
        e t = project t , all t

        combine : (S₊ 3 × typ V) ≃ typ U
        combine = compEquiv
          (Σ-cong-equiv-snd (λ x → invEquiv (e (fst unit x))))
          (compEquiv (Σ-cong-equiv-fst {B = fiber β} k) (isoToEquiv (total β)))

      map : S₊ 3 × typ V → typ U
      map (x , b) = fst (Ω→ q) b ∙ fst unit x

      compare : (x : S₊ 3) (b : typ V) → fst combine (x , b) ≡ map (x , b)
      compare x b =
          formula (fst unit x) (invEq (e (fst unit x)) b)
          ∙ cong (λ z → fst (Ω→ q) z ∙ fst unit x) (secEq (e (fst unit x)) b)

      equiv : isEquiv map
      equiv = subst isEquiv (funExt (λ { (x , b) → compare x b })) (snd combine)

-- The two axes in the quaternionic splitting suffice through dimension
-- eight. Looping the next James attachment gives the seven-connected map d.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; map-×)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; ⋁↪)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
import StemSeven.JamesStage
import CayleyDicksonPointedProjection as Hopf

module M = StemSeven.JamesStage.At 2
q = Hopf.projection-pointed
module Split = QuaternionicSplit.At q Hopf.Q.fibre-merely-pointed-sphere

B = S₊∙ 3 ⋁∙ₗ S₊∙ 6
X = Ω (S₊∙ 4)
Y = Ω M.stage
b = Ω→ M.bottom
unit = toSuspPointed (S₊∙ 3)
other = Ω→ q ∘∙ toSuspPointed (S₊∙ 6)

π₁ : B →∙ S₊∙ 3
π₁ = fst ∘ ⋁↪ , refl
π₂ : B →∙ S₊∙ 6
π₂ = snd ∘ ⋁↪ , refl

u : B →∙ X
u = (λ z → fst other (fst π₂ z) ∙ fst unit (fst π₁ z)) ,
  (cong₂ _∙_ (snd other) (snd unit) ∙ sym (rUnit refl))

d : B →∙ Y
d = b ∘∙ u

private
  axes : S₊ 3 × S₊ 6 → typ X
  axes = Split.map ∘ map-× (idfun _) (fst (toSuspPointed (S₊∙ 6)))

  abstract
    connected-axes : isConnectedFun 9 axes
    connected-axes = isConnectedComp Split.map _ 9
      (isEquiv→isConnected _ Split.equiv 9)
      (isConnected-map-× 9 _ (isConnectedFunSubtr 9 3 _
        (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))))

    rim : isConnected 8 (typ M.Q.fib)
    rim = isConnectedFun→isConnected 8 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 7
      (isConnectedFunSubtr 7 3 _ M.rim-connected)
      (isConnected→isConnectedFun 8 (sphereConnected 7)))

    stage : isConnected 5 (typ M.stage)
    stage = isConnectedFun→isConnected 5 (isConnectedComp (λ _ → tt) (fst M.read) 5
      (isConnected→isConnectedFun 5 (isConnectedPath 5 (sphereConnected 5) _ _))
      (isConnectedFunSubtr 5 7 _ M.read-connected))

    connected-bottom : isConnectedFun 8 (fst M.bottom)
    connected-bottom z = Tr.rec isPropIsContr
      (λ p → subst (λ t → isConnected 8 (Cubical.Foundations.Equiv.fiber (fst M.bottom) t)) p rim)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 3 stage) (pt M.stage) z))

abstract
  u-connected : isConnectedFun 9 (fst u)
  u-connected = isConnectedComp axes ⋁↪ 9 connected-axes
    (isConnected⋁↪ {A = S₊∙ 3} {B = S₊∙ 6} {n = 2} {m = 5} (sphereConnected 3) (sphereConnected 6))

  b-connected : isConnectedFun 7 (fst b)
  b-connected = isConnectedΩ→ 7 M.bottom connected-bottom

  d-connected : isConnectedFun 7 (fst d)
  d-connected = isConnectedComp (fst b) (fst u) 7 b-connected
    (isConnectedFunSubtr 7 2 _ u-connected)

  y-connected : isConnected 4 (typ Y)
  y-connected = isConnectedPath 4 stage _ _
