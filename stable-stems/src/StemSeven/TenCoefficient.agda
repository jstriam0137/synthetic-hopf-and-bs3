{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TenCoefficient where

-- Coefficient reduction, its connectivity in degree ten, and
-- exactness down to the dimension of the projective three-space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Path using (compPathR→PathP∙∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1)
open import StemSeven.LoopCoefficient using (module Down; triple)
open import StemSeven.CubeSuspension using (module On)
open import StemSeven.PowerCoefficients
open import StemSeven.CubeKernel using (Exact)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.FourteenKernel as K

T₈ = Ω T₉
T₇ = Ω T₈
T₆ = Ω T₇
module D₈ = Down 7 T₉ D₉.op D₉.three
module D₇ = Down 6 T₈ D₈.op D₈.three
module D₆ = Down 5 T₇ D₇.op D₇.three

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


      connected : isConnectedFun (suc (suc k)) (fst f) → isConnectedFun (suc k) (fst D.op)
      connected c = subst (isConnectedFun (suc k)) (funExt λ x → sym (D.loop x))
        (isConnectedComp (fst (Ω→ f)) (Kn→ΩKn+1 k) (suc k)
          (isConnectedΩ→ (suc k) f c)
          (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = k})) (suc k)))

  module L₁₂ = Lower 11 T₁₃ D₁₃.op D₁₃.three
  module L₁₁ = Lower 10 T₁₂ D₁₂.op D₁₂.three
  module L₁₀ = Lower 9 T₁₁ D₁₁.op D₁₁.three
  module L₉ = Lower 8 T₁₀ D₁₀.op D₁₀.three
  module L₈ = Lower 7 T₉ D₉.op D₉.three
  module L₇ = Lower 6 T₈ D₈.op D₈.three
  module L₆ = Lower 5 T₇ D₇.op D₇.three

abstract
  reduction₁₀ : isConnectedFun 11 (fst D₁₀.op)
  reduction₁₀ = L₁₀.connected (L₁₁.connected (L₁₂.connected reduction₁₃))
  exact₁₀ : Exact 10 T₁₀ D₁₀.op
  exact₁₀ = L₁₀.descend (L₁₁.descend K.exact)
  exact₈ : Exact 8 T₈ D₈.op
  exact₈ = L₈.descend (L₉.descend exact₁₀)
  exact₆ : Exact 6 T₆ D₆.op
  exact₆ = L₆.descend (L₇.descend exact₈)
