{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCupRestrictions where

-- The two top classes of the relative fibre are detected by the
-- product extensions of the mixed and square attaching maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; module PlusBis)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Wedge using (⋁↪)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import TernaryCup as D
open PlusBis
open Tr using (∣_∣ₕ)

X = S₊ 7
Y = S₊ 10
K = coHomK

private
  u : Y → K 10
  u = ∣_∣ₕ
  A B : coHom 10 D.Sq.P
  A = S.∣ u ∘ fst ∣₂
  B = S.∣ u ∘ snd ∣₂

  sq : (x : Y) → u x ⌣ₖ u x ≡ 0ₖ 20
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 10} {m = 10})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 10 10 (u (merid a j)) t)) k i

  abstract
    twice : (A +ₕ B) ⌣ (A +ₕ B) ≡ (A ⌣ B) +ₕ (A ⌣ B)
    twice = rightDistr-⌣ 10 10 A B (A +ₕ B) ∙ cong₂ _+ₕ_
      (leftDistr-⌣ 10 10 A A B
        ∙ cong (_+ₕ (A ⌣ B)) (cong S.∣_∣₂ (funExt λ p → sq (fst p))) ∙ lUnitₕ 20 _)
      (leftDistr-⌣ 10 10 B A B
        ∙ cong₂ _+ₕ_ commute (cong S.∣_∣₂ (funExt λ p → sq (snd p))) ∙ rUnitₕ 20 _)
      where
      commute : B ⌣ A ≡ A ⌣ B
      commute = gradedComm-⌣ 10 10 B A ∙ -ₕ^-EvenEven 10 10 refl refl _
        ∙ (cong (λ p → subst (λ n → coHom n D.Sq.P) p (A ⌣ B)) (isSetℕ _ _ (+'-comm 10 10) refl)
        ∙ transportRefl _)

    axes : {L Z : Type₀} (x : L) (c : isConnected 8 L)
      (level : isOfHLevel 17 Z) (conn : isConnected 3 Z) (f g : L × Y → Z) →
      ((a : L) → f (a , north) ≡ g (a , north)) → ((b : Y) → f (x , b) ≡ g (x , b)) →
      S.∣ f ∣₂ ≡ S.∣ g ∣₂
    axes {L} {Z} x c level conn f g l r = Tr.rec (S.squash₂ _ _) (λ p → cong S.∣_∣₂
      (isoFunInjective (elim.isIsoPrecompose incl 17 (λ _ → Z , level) connected) f g
        (funExt λ { (P.inl a) → l a ; (P.inr b) → r b ; (P.push tt i) → p i })))
      (fst (isConnectedPath 1 (isConnectedPath 2 conn _ _) (l x) (r north)))
      where
      incl : ((L , x) Cubical.HITs.Wedge.⋁ S₊∙ 10) → L × Y
      incl = ⋁↪ {A = L , x} {B = S₊∙ 10}
      connected : isConnectedFun 17 incl
      connected = isConnected⋁↪ {A = L , x} {B = S₊∙ 10} {n = 6} {m = 9} c (sphereConnected 10)

    seven : isOfHLevel 17 (K 7)
    seven = isOfHLevelPlus 8 (Tr.isOfHLevelTrunc _)

    ten : isOfHLevel 17 (K 10)
    ten = isOfHLevelPlus 5 (Tr.isOfHLevelTrunc _)

module At {F : Type₀} (a : X → F) (b : Y → F) (e : S₊∙ 10 →∙ S₊∙ 10)
  (x : F → K 7) (y : F → K 10)
  (ax : (z : X) → x (a z) ≡ ∣ z ∣ₕ) (by : (z : Y) → y (b z) ≡ ∣ z ∣ₕ)
  (ya : (z : X) → y (a z) ≡ 0ₖ 10) (xb : (z : Y) → x (b z) ≡ 0ₖ 7) where
  private
    h : Y → K 10
    h = u ∘ fst e
  mixed : F → K 17
  mixed v = x v ⌣ₖ y v
  square : F → K 20
  square v = y v ⌣ₖ y v
  right : D.Mix.P → D.Mix.P
  right t = fst t , fst e (snd t)
  both : D.Sq.P → D.Sq.P
  both t = fst e (fst t) , fst e (snd t)

  abstract
    cross : (m : D.Mix.P → F) → ((s : X) → m (s , north) ≡ a s) →
      ((s : Y) → m (north , s) ≡ b (fst e s)) →
      S.∣ mixed ∘ m ∣₂ ≡ S.∣ D.Mix.v ∘ right ∣₂
    cross m l r = cong₂ (_⌣_ {n = 7} {m = 10})
      (axes north (sphereConnected 7) seven (isConnectedSubtr 3 5 (isConnectedKn 6))
        (x ∘ m) (λ t → ∣ fst t ∣ₕ) (λ t → cong x (l t) ∙ ax t) (λ t → cong x (r t) ∙ xb _))
      (axes north (sphereConnected 7) ten (isConnectedSubtr 3 8 (isConnectedKn 9))
        (y ∘ m) (h ∘ snd) (λ t → cong y (l t) ∙ ya t ∙ cong u (sym (snd e)))
        (λ t → cong y (r t) ∙ by _))

    diagonal : (m : D.Sq.P → F) → ((s : Y) → m (s , north) ≡ b (fst e s)) →
      ((s : Y) → m (north , s) ≡ b (fst e s)) →
      S.∣ square ∘ m ∣₂ ≡ S.∣ (λ t → D.Sq.v (both t) +ₖ D.Sq.v (both t)) ∣₂
    diagonal m l r = cong₂ _⌣_ factors factors ∙ cong (S.map (_∘ both)) twice
      where
      factors : S.∣ y ∘ m ∣₂ ≡ S.∣ (λ t → h (fst t) +ₖ h (snd t)) ∣₂
      factors = axes north (isConnectedSubtr 8 3 (sphereConnected 10)) ten
        (isConnectedSubtr 3 8 (isConnectedKn 9)) (y ∘ m) _
        (λ t → cong y (l t) ∙ by _ ∙ sym (rUnitₖ 10 _) ∙ cong (h t +ₖ_) (cong u (sym (snd e))))
        (λ t → cong y (r t) ∙ by _ ∙ sym (lUnitₖ 10 _) ∙ cong (_+ₖ h t) (cong u (sym (snd e))))
