{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubeKernel where

-- Exactness on six-dimensional spaces, by three suspensions and
-- Blakers–Massey applied to the degree-nine mod-three cofiber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Path using (compPathR→PathP∙∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.LoopCoefficient using (module Down; triple)
open import StemSeven.CubeSuspension using (module On; Div)
open import StemSeven.JamesModThree using (module Nine)
import StemSeven.CubeReduction as R

Exact : (n : ℕ) (T : Pointed₀) (f : coHomK-ptd n →∙ T) → Type₁
Exact n T f = (A : Type₀) → Dim.Dimension ℓ-zero n A → (g : A → coHomK n) →
  ((x : A) → fst f (g x) ≡ pt T) → Div n ST.∣ g ∣₂

private
  module Lower (n : ℕ) (T : Pointed₀) (f : coHomK-ptd (suc (suc n)) →∙ T)
    (nil : (x : coHomK (suc (suc n))) → fst f (triple x) ≡ pt T) where
    module D = Down n T f nil
    k = suc n
    abstract
      descend : Exact (suc k) T f → Exact k (Ω T) D.op
      descend ex A dim g null = On.down n A g
        (ex (Susp A) (Dim.suspension k dim) (On.up n A g) vanish)
        where
        vanish : (x : Susp A) → fst f (On.up n A g x) ≡ pt T
        vanish north = snd f
        vanish south = snd f
        vanish (merid x i) j = compPathR→PathP∙∙
          {p = sym (snd f)} {q = sym (snd f)} {r = refl}
          {s = cong (fst f) (Kn→ΩKn+1 k (g x))}
          (sym (sym (D.loop (g x)) ∙ null x)) (~ j) i

  open Nine
  term : K → Unit
  term _ = tt
  module BM = BlakersMassey□ term three 9 8
    (isConnected→isConnectedFun 10 (isConnectedKn 8)) tripling
  gap = BM.toPullback
  high : isConnectedFun 10 gap
  high = isConnectedFunSubtr 10 7 gap BM.isConnected-toPullback
  point : C
  point = P.inl tt
  inj : K → C
  inj = P.inr
  τ : C → Z
  τ = Tr.∣_∣ₕ
  unit-connected : isConnectedFun 11 τ
  unit-connected = elim.isConnectedPrecompose τ 11
    (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , (λ s → refl))

  inject : coHomK-ptd 9 →∙ R.Y
  inject = ρ , refl
  seam : (x : coHomK 9) → τ point ≡ ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : coHomK 9) → ρ (triple x) ≡ pt R.Y
  nil x = sym (seam x) ∙ seam (0ₖ 9)

  abstract
    exact₉ : Exact 9 R.Y inject
    exact₉ A dim f p = PT.rec PT.squash₁ (λ s → direct (λ a → fst (s a)))
      (dim (λ a → fiber (cong {x = point} {y = inj (f a)} τ) (seam (0ₖ 9) ∙ sym (p a)))
        (λ a → isConnectedCong 10 τ unit-connected {a₀ = point} {a₁ = inj (f a)} _))
      where
      direct : ((a : A) → point ≡ inj (f a)) → Div 9 ST.∣ f ∣₂
      direct r = PT.map (λ s → ST.∣ (λ a → fst (s a)) ∣₂ ,
        cong ST.∣_∣₂ (funExt (λ a → cong (λ v → snd (fst v)) (snd (s a)))))
        (dim (λ a → fiber gap ((tt , f a) , r a)) (λ a → high _))

  module A = Lower 7 R.Y inject nil
  module B = Lower 6 (Ω R.Y) A.D.op A.D.three
  module L = Lower 5 (Ω (Ω R.Y)) B.D.op B.D.three

abstract
  exact : Exact 6 (Ω (Ω (Ω R.Y))) R.op
  exact = L.descend (B.descend (A.descend exact₉))
