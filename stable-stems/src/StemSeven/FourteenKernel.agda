{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FourteenKernel where

-- Exactness on twelve-dimensional spaces, by two suspensions and
-- Blakers–Massey applied to the degree-fourteen mod-three cofiber.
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
open import StemSeven.PowerCoefficients using (T₁₄; T₁₂; module D₁₂; module Fourteen)
open import StemSeven.CubeKernel using (Exact)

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

  open Fourteen
  term : K → Unit
  term _ = tt
  module BM = BlakersMassey□ term three 14 13
    (isConnected→isConnectedFun 15 (isConnectedKn 13)) tripling
  gap = BM.toPullback
  high : isConnectedFun 15 gap
  high = isConnectedFunSubtr 15 12 gap BM.isConnected-toPullback
  point : C
  point = P.inl tt
  inj : K → C
  inj = P.inr
  τ : C → Z
  τ = Tr.∣_∣ₕ
  unit-connected : isConnectedFun 16 τ
  unit-connected = elim.isConnectedPrecompose τ 16
    (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , (λ s → refl))

  inject : coHomK-ptd 14 →∙ T₁₄
  inject = ρ , refl
  seam : (x : coHomK 14) → τ point ≡ ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : coHomK 14) → ρ (triple x) ≡ pt T₁₄
  nil x = sym (seam x) ∙ seam (0ₖ 14)

  abstract
    exact₁₄ : Exact 14 T₁₄ inject
    exact₁₄ A dim f p = PT.rec PT.squash₁ (λ s → direct (λ a → fst (s a)))
      (dim (λ a → fiber (cong {x = point} {y = inj (f a)} τ) (seam (0ₖ 14) ∙ sym (p a)))
        (λ a → isConnectedCong 15 τ unit-connected {a₀ = point} {a₁ = inj (f a)} _))
      where
      direct : ((a : A) → point ≡ inj (f a)) → Div 14 ST.∣ f ∣₂
      direct r = PT.map (λ s → ST.∣ (λ a → fst (s a)) ∣₂ ,
        cong ST.∣_∣₂ (funExt (λ a → cong (λ v → snd (fst v)) (snd (s a)))))
        (dim (λ a → fiber gap ((tt , f a) , r a)) (λ a → high _))

  module A = Lower 12 T₁₄ inject nil
  module B = Lower 11 (Ω T₁₄) A.D.op A.D.three

abstract
  exact : Exact 12 T₁₂ D₁₂.op
  exact = B.descend (A.descend exact₁₄)
