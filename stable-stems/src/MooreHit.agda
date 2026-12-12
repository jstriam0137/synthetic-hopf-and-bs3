{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreHit where

-- Stabilize the existing Moore detector to maps into Ω⁷S⁹.
-- The low-dimensional statement detects 5120 times the composite.
-- The six-suspension kernel is killed by eight, which suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.ThirdExtension using (d3; degree)
open import StemSeven.FixedThird using (M; Coextension)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.FromThree using (S)
open import StemSeven.SphereAction using (module Read)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.SixKernel as Six
import StemSeven.FixedDetection as Det
open import ThirdTargets
import ThirdStabilization as R
open import MooreBoundary using (top; edge; radial; Constant)

Kernel : Type₀
Kernel = (x : fst S) → fst Six.E x ≡ 1π' 16 → pos 8 ℤ[ S ]· x ≡ 1π' 10

edge∙ : S₊∙ 5 →∙ M
edge∙ = edge , cong edge (sym (snd d3)) ∙ sym (radial (ptSn 5))

Hit : Coextension → Type₀
Hit y = Σ[ h ∈ (M →∙ V) ] ¬ Constant (fst h ∘ fst (fst y))

private
  raise = Ω→ R.unit
  convert = Ω→SphereMap∙ 6 {A = A}
  up = convert ∘∙ raise

  loose : (v : L) → T.∥ v ≡ refl ∥₁
  loose v = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3))) v refl))

  abstract
    drop : (v : S₊∙ 9 →∙ Ω (S₊∙ 3)) → Constant (fst up ∘ fst v) →
      ST.∣ raise ∘∙ v ∣₂ ≡ 1π' 9
    drop v (c , e) = cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        sym (Iso.ret i (fst raise (fst v x)))
          ∙ cong (Iso.inv i) (e x ∙ sym (e (ptSn 9))) ∙ Iso.ret i (fst raise (fst v (ptSn 9)))
          ∙ snd (raise ∘∙ v)))
      where
      i : Iso (typ ((Ω^ 6) A)) (typ V)
      i = IsoΩSphereMap 6

    convert-hit : Kernel → (y : Coextension) → (g : typ M → L) →
      ¬ pos 5120 ℤ[ S ]· Sphere.value 8 (g ∘ fst (fst y)) ≡ 1π' 10 →
      g top ≡ refl → Hit y
    convert-hit kernel y g nz base = (up ∘∙ (g , base)) , λ c → nz
      (multiply S (Sphere.value 8 (g ∘ fst (fst y))) 640 8 ∙ cong (pos 640 ℤ[ S ]·_)
        (kernel (Sphere.value 8 (fst v)) (cong (fst Six.E) (Read.pointed 8 v)
          ∙ R.forward v (drop v c))) ∙ rUnitℤ· S (pos 640))
      where
      v : S₊∙ 9 →∙ Ω (S₊∙ 3)
      v = (g , base) ∘∙ fst y

abstract
  exists : Kernel → (y : Coextension) → T.∥ Hit y ∥₁
  exists kernel y = T.rec T.squash₁ (λ { (g , e) →
    T.map (convert-hit kernel y g e) (loose (g top)) }) (Det.hits y)

  period : (h : M →∙ V) → pos 3 ℤ[ H ]· ST.∣ h ∘∙ edge∙ ∣₂ ≡ 1π' 5
  period h = let f = h ∘∙ edge∙
                 p = π'∘∙Hom 4 f in
    cong (pos 3 ℤ[ H ]·_) (cong ST.∣_∣₂ (sym (∘∙-idˡ f)))
      ∙ sym (homPresℤ· p ST.∣ idfun∙ _ ∣₂ (pos 3))
      ∙ cong (fst p) (sym degree) ∙ cong ST.∣_∣₂
        (→∙Homogeneous≡ (homogeneous 6) (funExt λ x → cong (fst h) (sym (radial x)) ∙ snd h))
