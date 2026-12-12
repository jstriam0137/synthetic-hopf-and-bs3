{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubeReduction where

-- A degree-six coefficient map into three loops of the actual
-- mod-three degree-nine model. Its composite with tripling is null.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel; rUnit; lUnit)
open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties
open import StemSeven.JamesModThree using (module Nine)

open import StemSeven.LoopCoefficient using (triple; module Down)

Y : Pointed₀
Y = Nine.Z , Nine.ρ (0ₖ 9)

private
  inject : coHomK-ptd 9 →∙ Y
  inject = Nine.ρ , refl
  base : Nine.Z
  base = Tr.∣ P.inl tt ∣ₕ
  seam : (x : coHomK 9) → base ≡ Nine.ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : coHomK 9) → Nine.ρ (triple x) ≡ pt Y
  nil x = sym (seam x) ∙ seam (0ₖ 9)

  module A = Down 7 Y inject nil
  module B = Down 6 (Ω Y) A.op A.three
  module C = Down 5 (Ω (Ω Y)) B.op B.three

open C public using (op; three; add)
