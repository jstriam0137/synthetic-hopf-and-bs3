{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LineCartan where

-- The first reduced power on products of a spherical class
-- of degree two and an arbitrary integral class of degree two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.HITs.Sn using (S₊)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import StemSeven.JamesModThree using (module Nine)
open import StemSeven.ReducedPower using (ThreeLaw; eight; module With)
open import StemSeven.ReducedPowerLoops using (step)
open import StemSeven.LoopCoefficient using (triple; module Down)
open import StemSeven.CupBinomial using (cube)
open import StemSeven.CubeReduction using (Y; op)
import StemSeven.SphericalCartan as S
import StemSeven.ReducedPowerLoops as Loops

inject : coHomK-ptd 9 →∙ Y
inject = Nine.ρ , refl

private
  base : Nine.Z
  base = Tr.∣ P.inl tt ∣ₕ
  seam : (x : coHomK 9) → base ≡ Nine.ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : coHomK 9) → Nine.ρ (triple x) ≡ pt Y
  nil x = sym (seam x) ∙ seam (0ₖ 9)
  module A = Down 7 Y inject nil
  module B = Down 6 (Ω Y) A.op A.three
  module C = Down 5 (Ω (Ω Y)) B.op B.three

reduce : coHomK 8 → typ eight
reduce x = cong Nine.ρ (Kn→ΩKn+1 8 x)

twocube : coHomK 2 → coHomK 6
twocube x = cube x +ₖ cube x

abstract
  pointed : {X T : Pointed₀} (f g : X →∙ Ω T) → ((x : typ X) → fst f x ≡ fst g x) → f ≡ g
  pointed f g h = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt h)

  down : step 6 (step 7 (step 8 inject)) ≡ op
  down = cong (step 6) (cong (step 7) (sym (pointed _ _ A.loop))
    ∙ sym (pointed _ _ B.loop)) ∙ sym (pointed _ _ C.loop)

  plain : (x : coHomK 8) → fst (step 8 inject) x ≡ reduce x
  plain x = sym (doubleCompPath-filler refl (reduce x) refl)

  natural : (n : ℕ) {B T : Pointed₀} (g : B →∙ T) (f : coHomK-ptd (suc n) →∙ B) →
    step n (g ∘∙ f) ≡ Ω→ g ∘∙ step n f
  natural n g f = pointed _ _ λ x → Ω→∘ g f (Kn→ΩKn+1 n x)

  add : (x y : coHomK 8) → reduce (x +ₖ y) ≡ reduce x ∙ reduce y
  add x y = sym (A.loop _ ∙ plain _) ∙ A.add x y ∙ cong₂ _∙_ (A.loop _ ∙ plain _) (A.loop _ ∙ plain _)

module On (h : ThreeLaw) where
  open With h using (odd; p₅; at-four)
  φ = fst odd
  abstract
    two : (v : coHomK 2) → fst (step 2 (step 3 odd)) v ≡ fst op (twocube v)
    two v = cong (λ f → fst (step 2 (step 3 f)) v) (sym (pointed _ _ at-four))
      ∙ Loops.On.value h v

    line : (a : S₊ 2) (v : coHomK 2) →
      φ (_⌣ₖ_ {n = 2} Tr.∣ a ∣ₕ v) ≡ reduce (_⌣ₖ_ {n = 2} Tr.∣ a ∣ₕ (twocube v))
    line a v = S.compare 1 1 5 eight odd (step 8 inject) v (twocube v)
      (two v ∙ cong (λ f → fst f (twocube v)) (sym down)) a ∙ plain _
