{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySuspension where

-- Unreduced positive-dimensional cohomology and suspension,
-- keeping the change of coefficients explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; isoToEquiv; iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (isConnectedEM; isHomogeneousEM; inducedFun-EM)
open import TernaryCohomology
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Data.Unit using (Unit)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (EM≃ΩEM+1; EM→ΩEM+1; EMFun-EM→ΩEM+1; inducedFun-EM0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)

private
  module Point {B : Type₀} (b : B) (c : isConnected 3 B) (P : B → Type₀) where
    in' : P b → Σ B P
    in' z = b , z

    enough : isEquiv (S.map in')
    enough = isoToIsEquiv (iso (S.map in') (S.rec S.squash₂ (λ z → g (fst z) (snd z)))
      (S.elim (λ _ → S.isSetPathImplicit) λ z → Iso.inv j (λ _ x → cong (S.map in') (β x)) (fst z) (snd z))
      (S.elim (λ _ → S.isSetPathImplicit) β))
      where
      u : Unit → B
      u _ = b
      i = elim.isIsoPrecompose u 2 (λ a → (P a → S.∥ P b ∥₂) , isSetΠ λ _ → S.squash₂)
        (isConnectedPoint 2 c b)
      g : (a : B) → P a → S.∥ P b ∥₂
      g = Iso.inv i (λ _ → S.∣_∣₂)
      β : (x : P b) → g b x ≡ S.∣ x ∣₂
      β x = funExt⁻ (funExt⁻ (Iso.sec i (λ _ → S.∣_∣₂)) tt) x
      j = elim.isIsoPrecompose u 2
        (λ a → ((x : P a) → S.map in' (g a x) ≡ S.∣ a , x ∣₂) ,
           isSetΠ λ _ → S.isSetPathImplicit)
        (isConnectedPoint 2 c b)

  module Circle (A : Ab) where
    Y = EM∙ A 1
    read' : fst A → S₊ 1 → typ Y
    read' x base = pt Y
    read' x (loop i) = EM→ΩEM+1 0 x i
    mark : fst A → H (S₊ 1) 1 A
    mark x = S.∣ read' x ∣₂

    mono : {x y : fst A} → mark x ≡ mark y → x ≡ y
    mono {x} {y} p = T.rec (hLevelEM A 0 _ _) (λ e →
      sym (retEq j x) ∙ cong (invEq j) (doubleCompPath-filler refl (EM→ΩEM+1 0 x) refl
        ∙ cong (λ z → fst (Ω→ z) loop)
          (→∙Homogeneous≡ {A∙ = S₊∙ 1} {B∙ = Y} {f∙ = read' x , refl} {g∙ = read' y , refl} (isHomogeneousEM 1) e)
        ∙ sym (doubleCompPath-filler refl (EM→ΩEM+1 0 y) refl)) ∙ retEq j y)
      (Iso.fun S.PathIdTrunc₀Iso p)
      where
      j = EM≃ΩEM+1 {G = A} 0

    equiv : isEquiv mark
    equiv = isEmbedding×isSurjection→isEquiv (injEmbedding S.squash₂ mono ,
      S.elim (λ _ → isProp→isSet T.squash₁) λ f → Tr.rec T.squash₁
        (λ p → T.map (λ { (v , t) → v , t ∙ cong S.∣_∣₂ (funExt λ { base → refl ; (loop i) → refl }) }) (step (f base) p (cong f loop))) (fst (isConnectedPath 1 (isConnectedEM 1) _ _)))
      where
      run : (u : typ Y) → u ≡ u → S₊ 1 → typ Y
      run u h base = u
      run u h (loop i) = h i
      step : (u : typ Y) → pt Y ≡ u → (h : u ≡ u) → T.∥ fiber mark S.∣ run u h ∣₂ ∥₁
      step _ = J (λ u _ → (h : u ≡ u) → T.∥ fiber mark S.∣ run u h ∣₂ ∥₁)
        (λ h → let j = EM≃ΩEM+1 {G = A} 0 in T.∣ invEq j h ,
          cong S.∣_∣₂ (funExt λ { base → refl ; (loop i) k → secEq j h k i }) ∣₁)

  circle : Line (S₊ 1) 1
  read circle A _ = Circle.mark A , Circle.equiv A
  law circle _ _ f x = cong S.∣_∣₂ (funExt λ { base → inducedFun-EM0ₖ {ϕ = f} 1
    ; (loop i) j → EMFun-EM→ΩEM+1 {ϕ = f} 0 x (~ j) i })

module Shift (X : Type₀) (n : ℕ) where
  private
    d = suc n
    module At (A : Ab) where
      Y = EM A (suc d)
      y = pt (EM∙ A (suc d))
      B : Y → Y → Type₀
      B a b = X → a ≡ b
      D : Y → Type₀
      D a = Σ Y (B a)
      E = Σ Y D

      form : Iso E (Susp X → Y)
      Iso.fun form (a , b , h) north = a
      Iso.fun form (a , b , h) south = b
      Iso.fun form (a , b , h) (merid x i) = h x i
      Iso.inv form f = f north , f south , λ x → cong f (merid x)
      Iso.ret form _ = refl
      Iso.sec form f = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

      up : (X → EM A d) → Susp X → Y
      up f = Iso.fun form (y , y , EM→ΩEM+1 d ∘ f)

      ready : isEquiv (S.map up)
      ready = subst isEquiv (funExt (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl))
        (snd (compEquiv (compEquiv u v) (compEquiv w z)))
        where
        c : isConnected 3 Y
        c = isConnectedSubtr' n 3 (isConnectedEM {G' = A} (suc d))
        t = EM≃ΩEM+1 {G = A} d
        u = isoToEquiv (S.setTruncIso (iso (λ (f : X → EM A d) → fst t ∘ f) (λ g → invEq t ∘ g)
          (λ g → funExt λ x → secEq t (g x)) (λ f → funExt λ x → retEq t (f x))))
        v = S.map (Point.in' y c (B y)) , Point.enough y c (B y)
        w = S.map (Point.in' y c D) , Point.enough y c D
        z = isoToEquiv (S.setTruncIso form)

  move : Line X d → Line (Susp X) (suc d)
  read (move l) A a = compEquiv (read l A a) (S.map (At.up A) , At.ready A)
  law (move l) {A} {B} a b f x = natural (fst (read l A a) x) ∙ cong (S.map (At.up B)) (law l a b f x)
    where
    natural : (t : H X d A) → post {Susp X} {suc d} f (S.map (At.up A) t) ≡ S.map (At.up B) (post {X} {d} f t)
    natural = S.elim (λ _ → S.isSetPathImplicit) (λ g → cong S.∣_∣₂ (funExt λ
      { north → inducedFun-EM0ₖ {ϕ = f} (suc d)
      ; south → inducedFun-EM0ₖ {ϕ = f} (suc d)
      ; (merid x i) j → EMFun-EM→ΩEM+1 {ϕ = f} d (g x) (~ j) i }))

  shift : (A : Ab) → H X d A ≃ H (Susp X) (suc d) A
  shift A = S.map (At.up A) , At.ready A

  invert : Line (Susp X) (suc d) → Line X d
  read (invert l) A a = compEquiv (read l A a) (invEquiv (shift A))
  law (invert l) {A} {B} a b f x = sym (retEq (shift B) _) ∙ cong (invEq (shift B))
    (sym (natural _) ∙ cong (post {Susp X} {suc d} f) (secEq (shift A) _) ∙ law l a b f x)
    where
    natural : (t : H X d A) → post {Susp X} {suc d} f (S.map (At.up A) t) ≡ S.map (At.up B) (post {X} {d} f t)
    natural = S.elim (λ _ → S.isSetPathImplicit) (λ g → cong S.∣_∣₂ (funExt λ
      { north → inducedFun-EM0ₖ {ϕ = f} (suc d)
      ; south → inducedFun-EM0ₖ {ϕ = f} (suc d)
      ; (merid x i) j → EMFun-EM→ΩEM+1 {ϕ = f} d (g x) (~ j) i }))

  forward : Quiet X d → Quiet (Susp X) (suc d)
  forward q A a = isOfHLevelRespectEquiv 0 (shift A) (q A a)

  back : Quiet (Susp X) (suc d) → Quiet X d
  back q A a = isOfHLevelRespectEquiv 0 (invEquiv (shift A)) (q A a)

sphere : (n : ℕ) → Line (S₊ (suc n)) (suc n)
sphere zero = circle
sphere (suc n) = Shift.move (S₊ (suc n)) n (sphere n)
