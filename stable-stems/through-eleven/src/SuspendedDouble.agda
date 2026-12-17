{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedDouble where

-- A map into S⁹ in the tenth stem that is stably zero has
-- twice its class zero already at S¹¹. We use free homotopies
-- so the statement is insensitive to the basepoints of join charts.
open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFunComp; suspFunIdFun)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; ∙Π; ∙Π∘∙; ∙Π-rUnit; ∙Π-lUnit)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.JamesJoin using (Suspⁿ; up)
open import StemSeven.Signs using (module At)
open import StableStems.Range using (module Stem)
open import SuspendedClasses using (pointed)
open import SuspensionComposition using (iterate; module Along; module Degree)
open import TenthSuspensions using (A; E₁₁; module Eleven)

Null : {X Y : Type₀} → (X → Y) → Type₀
Null {X} {Y} f = T.∥ Σ[ y ∈ Y ] ((x : X) → f x ≡ y) ∥₁

abstract
  replace : {X Y : Type₀} {f g : X → Y} → ((x : X) → f x ≡ g x) → Null g → Null f
  replace p = T.map (λ { (z , h) → z , λ x → p x ∙ h x })

  pre : {X Y Z : Type₀} (f : X → Y) {g : Y → Z} → Null g → Null (g ∘ f)
  pre f = T.map (λ { (z , h) → z , h ∘ f })

  cancel : {X Y Z : Type₀} (e : X ≃ Y) (g : Y → Z) → Null (g ∘ fst e) → Null g
  cancel e g = T.map (λ { (z , h) → z , λ x → cong g (sym (secEq e x)) ∙ h (invEq e x) })

  compose-up : {X Y Z : Type₀} (n : ℕ) (g : Y → Z) (f : X → Y) →
    up n (g ∘ f) ≡ up n g ∘ up n f
  compose-up zero g f = refl
  compose-up (suc n) g f = cong suspFun (compose-up n g f) ∙ suspFunComp (up n g) (up n f)

  through : {X Y Z : Type₀} (n : ℕ) (g : Y → Z) (f : X → Y) →
    Null (up n g) → Null (up n (g ∘ f))
  through n g f p = replace (funExt⁻ (compose-up n g f)) (pre (up n f) p)

  onto : {X Y Z : Type₀} (n : ℕ) (g : Y → Z) (e : X ≃ Y) →
    Null (up n (g ∘ fst e)) → Null (up n g)
  onto n g e p = replace (funExt⁻ (cong (up n) (funExt λ y → cong g (sym (secEq e y)))))
    (through n (g ∘ fst e) (invEq e) p)

  from-class : {X Y : Pointed₀} (f : X →∙ Y) → ∣ f ∣₂ ≡ ∣ const∙ X Y ∣₂ → Null (fst f)
  from-class {Y = Y} f p = T.map (λ q → pt Y , λ x → cong (λ u → fst u x) q)
    (Iso.fun (ST.PathIdTrunc₀Iso {a = f} {b = const∙ _ Y}) p)

  to-class : {X Y : Pointed₀} (f : X →∙ Y) →
    Cubical.Homotopy.Connected.isConnected 3 (typ Y) → Null (fst f) → ∣ f ∣₂ ≡ ∣ const∙ X Y ∣₂
  to-class {X} f conn = T.rec (ST.squash₂ _ _) (λ { (y , h) →
    pointed conn f (const∙ _ _) (funExt λ x → h x ∙ sym (h (pt X)) ∙ snd f) })

-- The diagonal of a unital multiplication has degree two.
module Squaring (m : S₊ 3 → S₊ 3 → S₊ 3)
  (l : (x : S₊ 3) → m (ptSn 3) x ≡ x)
  (r : (x : S₊ 3) → m x (ptSn 3) ≡ x) where
  private
    X = S₊∙ 3
    a b : X →∙ (X ×∙ X)
    a = (λ x → x , pt X) , refl
    b = (λ x → pt X , x) , refl
    μ : (X ×∙ X) →∙ X
    μ = (λ z → m (fst z) (snd z)) , l (pt X)
    x y : (X ×∙ X) →∙ X
    x = fst , refl
    y = snd , refl
    module G = GroupStr (snd (π'Gr 2 X))
  sq : X →∙ X
  sq = (λ t → m t t) , l (pt X)
  abstract
    degree : ∣ sq ∣₂ ≡ pos 2 ℤ[ π'Gr 2 X ]· ∣ idfun∙ X ∣₂
    degree = pointed conn sq (μ ∘∙ ∙Π a b) (funExt λ t → cong (fst μ)
      (≡-× (sym (cong (λ u → fst u t) x-id)) (sym (cong (λ u → fst u t) y-id))))
      ∙ cong ∣_∣₂ (∙Π∘∙ 2 a b μ)
      ∙ cong₂ G._·_ (pointed conn (μ ∘∙ a) (idfun∙ X) (funExt r))
        (pointed conn (μ ∘∙ b) (idfun∙ X) (funExt l))
      ∙ sym (At.double (π'Gr 2 X) _)
      where
      conn : Cubical.Homotopy.Connected.isConnected 3 (S₊ 3)
      conn = isConnectedSubtr 3 1 (sphereConnected 3)
      x-id : x ∘∙ ∙Π a b ≡ idfun∙ X
      x-id = ∙Π∘∙ 2 a b x ∙ cong₂ ∙Π (∘∙-idˡ (idfun∙ X)) (snd (post∘∙ X (idfun∙ X)))
        ∙ ∙Π-rUnit (idfun∙ X)
      y-id : y ∘∙ ∙Π a b ≡ idfun∙ X
      y-id = ∙Π∘∙ 2 a b y ∙ cong₂ ∙Π (snd (post∘∙ X (idfun∙ X))) (∘∙-idˡ (idfun∙ X))
        ∙ ∙Π-lUnit (idfun∙ X)

private
  open IsGroupHom
  module A₁₁ = GroupStr (snd (A 11))
  stabilize = Stem.stabilize 10 5

  abstract
    stable-zero : (h : S₊∙ 19 →∙ S₊∙ 9) → Null (up 8 (fst h)) →
      isInKer E₁₁ (fst (iterate 18 8 2) ∣ h ∣₂)
    stable-zero h p = sym (retEq (fst stabilize) _)
      ∙ cong (invEq (fst stabilize)) (Along.computes 18 8 8 h
        ∙ to-class (Along.ordinary 18 8 8 h) (isConnectedSubtr 3 15 (sphereConnected 17)) p
        ∙ sym (pres1 (snd stabilize))) ∙ retEq (fst stabilize) _

    twice : (x : fst (A 11)) → isInKer E₁₁ x → pos 2 ℤ[ A 11 ]· x ≡ A₁₁.1g
    twice x p = Sum.rec (λ q → cong (pos 2 ℤ[ A 11 ]·_) q ∙ rUnitℤ· (A 11) (pos 2))
      (λ q → cong (pos 2 ℤ[ A 11 ]·_) q ∙ At.double (A 11) Eleven.square ∙ Eleven.twice)
      (Eleven.kernel x p)

    pointed-double : (s : S₊∙ 3 →∙ S₊∙ 3) →
      ∣ s ∣₂ ≡ pos 2 ℤ[ π'Gr 2 (S₊∙ 3) ]· ∣ idfun∙ (S₊∙ 3) ∣₂ →
      (h : S₊∙ 19 →∙ S₊∙ 9) → Null (up 8 (fst h)) →
      Null (up 2 (fst h ∘ up 16 (fst s)))
    pointed-double s degree h p = subst Null (sym (compose-up 2 (fst h) (up 16 (fst s))))
      (from-class (v ∘∙ Along.ordinary 2 2 18 s)
        (cong (fst post) (Degree.preserves 2 18 s (pos 2) degree)
          ∙ homPresℤ· post ∣ idfun∙ (S₊∙ 21) ∣₂ (pos 2)
          ∙ cong (pos 2 ℤ[ A 11 ]·_) (cong ∣_∣₂ (∘∙-idˡ v) ∙ sym (Along.computes 18 8 2 h))
          ∙ twice _ (stable-zero h p)))
      where
      v : S₊∙ 21 →∙ S₊∙ 11
      v = Along.ordinary 18 8 2 h
      post : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 20 (S₊∙ 21)) (A 11)
      post = π'∘∙Hom 20 v

abstract
  double : (s : S₊∙ 3 →∙ S₊∙ 3) →
    ∣ s ∣₂ ≡ pos 2 ℤ[ π'Gr 2 (S₊∙ 3) ]· ∣ idfun∙ (S₊∙ 3) ∣₂ →
    (h : S₊ 19 → S₊ 9) → Null (up 8 h) → Null (up 2 (h ∘ up 16 (fst s)))
  double s degree h p = Tr.rec T.squash₁ (λ e → pointed-double s degree (h , e) p)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 8 (sphereConnected 9)) (h (ptSn 19)) (ptSn 9)))
