{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherTernaryKernel where

-- The kernel of reduction modulo three in every degree n ≥ 2
-- on spaces of dimension ≤ n. Exactness also descends along
-- the chosen tower of coefficient maps.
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
open import TernaryCoefficientTower using (module Top; module Coeff; module Lower)
open import Cubical.Data.Nat using (_+_; +-suc; +-comm)
open import HighFirstPower using (module B)
open import TernaryCartan using ()
open import StemSeven.CubeKernel using (Exact)

module Step {n : ℕ} {T : Pointed₀} (c : TernaryCoefficientTower.Coeff (suc n) T) where
  module A = Coeff c
  module D = Lower c
  k = suc n
  abstract
    descend : Exact (suc k) T A.op → Exact k (Ω T) (Coeff.op D.next)
    descend ex X dim g null = On.down n X g
      (ex (Susp X) (Dim.suspension k dim) (On.up n X g) vanish)
      where
      vanish : (x : Susp X) → fst A.op (On.up n X g x) ≡ pt T
      vanish north = snd A.op
      vanish south = snd A.op
      vanish (merid x i) j = compPathR→PathP∙∙
        {p = sym (snd A.op)} {q = sym (snd A.op)} {r = refl}
        {s = cong (fst A.op) (Kn→ΩKn+1 k (g x))}
        (sym (sym (D.D.loop (g x)) ∙ null x)) (~ j) i

module At (n : ℕ) where
  module R = Top n
  open R.A
  m = 2 + n
  term : K → Unit
  term _ = tt
  module BM = BlakersMassey□ term three m (suc n)
    (isConnected→isConnectedFun (suc m) (isConnectedKn (suc n))) tripling
    using (isConnected-toPullback; toPullback)
  gap = BM.toPullback
  high : isConnectedFun (suc m) gap
  high = isConnectedFunSubtr (suc m) n gap (subst (λ j → isConnectedFun j gap) (+-suc m n ∙ +-comm (suc m) n) BM.isConnected-toPullback)
  point : C
  point = P.inl tt
  inj : K → C
  inj = P.inr
  τ : C → Z
  τ = Tr.∣_∣ₕ
  unit-connected : isConnectedFun (2 + m) τ
  unit-connected = elim.isConnectedPrecompose τ (2 + m)
    (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , (λ s → refl))

  abstract
    top : Exact m R.Y (Coeff.op R.initial)
    top A dim f p = PT.rec PT.squash₁ (λ s → direct (λ a → fst (s a)))
      (dim (λ a → fiber (cong {x = point} {y = inj (f a)} τ) (R.seam (0ₖ m) ∙ sym (p a)))
        (λ a → isConnectedCong (suc m) τ unit-connected {a₀ = point} {a₁ = inj (f a)} _))
      where
      direct : ((a : A) → point ≡ inj (f a)) → Div m ST.∣ f ∣₂
      direct r = PT.map (λ s → ST.∣ (λ a → fst (s a)) ∣₂ ,
        cong ST.∣_∣₂ (funExt (λ a → cong (λ v → snd (fst v)) (snd (s a)))))
        (dim (λ a → fiber gap ((tt , f a) , r a)) (λ a → high _))

abstract
  exact : Exact 30 HighFirstPower.Z (Coeff.op TernaryCartan.C.next)
  exact = Step.descend B.next (Step.descend (Top.initial 30) (At.top 30))
