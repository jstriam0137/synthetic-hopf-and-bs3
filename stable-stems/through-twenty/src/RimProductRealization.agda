{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProductRealization where

-- Normalize the two bottom classes using the marked axes. In degree
-- ten take the class from the quotient, so it vanishes on the rim.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout using (inl; inr; push; cofib)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import RimProductMap using (X; Y; D; mixed; module Along; module A)
open import RimProductComparison using (Columns; module On)
open import RimCupRestrictions using (K)
open import TernaryCohomology using (Ab; Small; C)
open Tr using (∣_∣ₕ)

Model : Pointed₀
Model = D , mixed (north , north)

Comparison : {F : Pointed₀} → (Model →∙ F) → Type₁
Comparison {F} j = (V : Ab) → Small V → isEquiv (λ (f : typ F → EM V 22) → f ∘ fst j)

module At {F : Pointed₀} (c : isConnected 8 (typ F)) (z : Columns (typ F))
  (a : S₊∙ 7 →∙ F) (b : S₊∙ 10 →∙ F)
  (ca : isConnectedFun 10 (fst a)) (cb : isConnectedFun 13 (λ t → inr {f = λ _ → tt} {g = fst a} (fst b t)))
  (e : S₊∙ 10 →∙ S₊∙ 10) (aut : (n : ℕ) → isEquiv (λ (f : Y → EM C n) → f ∘ fst e)) where
  module B = Along (isConnectedSubtr 3 5 c) (fst a) (fst b) e

  private
    Q = cofib (fst a)
    u : Y → Q
    u t = inr (fst b t)
    first = elim.isIsoPrecompose (fst a) 9 (λ _ → K 7 , Tr.isOfHLevelTrunc 9)
      (isConnectedFunSubtr 9 1 _ ca)
    second = elim.isIsoPrecompose u 12 (λ _ → K 10 , Tr.isOfHLevelTrunc 12)
      (isConnectedFunSubtr 12 1 _ cb)

    x : typ F → K 7
    x = Iso.inv first ∣_∣ₕ
    t : Q → K 10
    t = Iso.inv second ∣_∣ₕ
    y : typ F → K 10
    y = t ∘ inr

    ax : (s : X) → x (fst a s) ≡ ∣ s ∣ₕ
    ax = funExt⁻ (Iso.sec first ∣_∣ₕ)
    by : (s : Y) → y (fst b s) ≡ ∣ s ∣ₕ
    by = funExt⁻ (Iso.sec second ∣_∣ₕ)
    ya : t (inl tt) ≡ 0ₖ 10 → (s : X) → y (fst a s) ≡ 0ₖ 10
    ya p s = cong t (sym (push s)) ∙ p
    xb : x (fst b north) ≡ 0ₖ 7 → (s : Y) → x (fst b s) ≡ 0ₖ 7
    xb p s = cong (Tr.rec (Tr.isOfHLevelTrunc 9) (x ∘ fst b))
      (isContr→isProp (isConnectedSubtr 9 2 (sphereConnected 10)) ∣ s ∣ₕ ∣ north ∣ₕ) ∙ p

  module Mark (frame : B.Chart) where
    open B.Chart frame
    map : Model →∙ F
    map = j , mx north ∙ snd a
    abstract
      equivalence : Comparison map
      equivalence V w = Tr.rec (isPropIsEquiv _) (λ p → Tr.rec (isPropIsEquiv _) (λ q →
        On.Chart.equivalence c z (fst a) (fst b) e aut x y ax by (ya p) (xb q) frame V w)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (isConnectedKn 6)) _ _)))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 9 (isConnectedKn 9)) _ _))

  abstract
    choose : T.∥ B.Chart ∥₁ →
      T.∥ Σ[ j ∈ (Model →∙ F) ] (isConnectedFun 4 (fst j) × Comparison j) ∥₁
    choose = T.map λ h → Mark.map h ,
      isConnectedFunCancel' (fst (Mark.map h)) (λ _ → tt) 4 (isConnected→isConnectedFun 5 (isConnectedSubtr 5 3 c))
        (isConnected→isConnectedFun 4 (isConnectedSubtr 4 4 A.connected)) ,
      Mark.equivalence h
