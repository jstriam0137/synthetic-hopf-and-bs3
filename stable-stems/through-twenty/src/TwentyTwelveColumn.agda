{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyTwelveColumn where

-- The cubic ν-coordinate in π₃₂(S²³) dies under W₁₂ by the
-- previous calculation of W₁₂ν². Thus the attaching map contributes
-- at most four elements to the kernel of E₁₂.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module BinaryCoordinateQuotient where
  -- A map that kills the first coordinate in C₂ × K factors through K.
  -- The remaining map is explicit even when the size bound on K is merely given.

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; source-bound)
  open IsGroupHom

  module At {K G H : Group₀} (f : GroupHom G H)
    (e : GroupEquiv (DirProd (ℤGroup/ 2) K) G)
    (zero : isInKer f (fst (fst e) (fone , GroupStr.1g (snd K)))) where
    private
      module A = GroupStr (snd K)
      module B = GroupStr (snd H)
      g = compGroupHom (GroupEquiv→GroupHom e) f
    axis : GroupHom K H
    axis = (λ y → fst g (fzero , y)) , makeIsGroupHom (λ x y → pres· (snd g) (fzero , x) (fzero , y))

    abstract
      factors : (i : Fin 2) (y : fst K) → fst g (i , y) ≡ fst axis y
      factors = ℤ/2-elim {A = λ i → (y : fst K) → fst g (i , y) ≡ fst axis y}
        (λ _ → refl)
        (λ y → cong (λ z → fst g (fone , z)) (sym (A.·IdL y))
          ∙ pres· (snd g) (fone , A.1g) (fzero , y)
          ∙ cong (B._· fst axis y) zero ∙ B.·IdL _)

      cover : (x : fst G) → isInIm axis (fst f x)
      cover x = let i , y = invEq (fst e) x
        in T.∣ y , sym (factors i y) ∙ cong (fst f) (secEq (fst e) x) ∣₁

      bound : (m : ℕ) → Bound m (fst K) → ImageBound m (fst f)
      bound m small = image-via (fst f) (fst axis) cover (source-bound (fst axis) small)

open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper)
open import BinaryDescent using (module Step)
open import SuspensionComposition using (iterate; raise)
open import MuClassification using (exists; Candidate)
open import StableStems.Range using (module Stem)
open import SplitKernel using (a₁)
open import ChosenCharts using (P)
open import MuProduct using (ν³; cube-axis)
open import NineClassification using (ninth-stem)
open import LowProducts using (ν)
open import OddSphereFiniteness using (module Odd)
open import TwentyRimBound using (A; c; thirteen)
import BinaryKernelBound

import RightSuspension
import StemSeven.EtaPre as Pre
import NineKernel
import TwelveNuSquare
import JamesGap
open IsGroupHom
open ST using (∣_∣₂)

module J = JamesGap.At 10 29
P₁₂ = J.Current.attaching
E₁₂ = J.E
module R₁₂ = Step (c 12) (c 13) E₁₂
module K₁₂ = BinaryKernelBound.At (c 12) E₁₂ using (BoundAt; bound; via)
private
  module R = RightSuspension.Along 15 18 10 (ν 11) using (natural)
  module D = Pre.With (raise 18 15 12 (ν 11)) using (module At; commute)
  up = iterate 19 10 12
  action = compGroupHom up P₁₂
  module W = NineKernel.James.W 10 using (w)

  abstract
    vanish : isInKer action ν³
    vanish =
      let x = ∣ ν 6 ∘∙ ν 9 ∣₂
          y = fst (iterate 16 10 12) x
      in cong (fst action) (cong ∣_∣₂ (sym (∘∙-assoc (ν 6) (ν 9) (ν 12))))
        ∙ cong (fst P₁₂) (R.natural 12 x)
        ∙ D.commute W.w y
        ∙ cong (fst (D.At.by (S₊∙ 12))) (TwelveNuSquare.zero y)
        ∙ pres1 (snd (D.At.by (S₊∙ 12)))

module From (e : GroupEquiv P (Stem.G 9 0)) (mark : fst (fst e) a₁ ≡ ν³) where
  basis = compGroupEquiv e (Stem.stabilize 9 12)
  open BinaryCoordinateQuotient.At P₁₂ basis
    (cong (fst action) mark ∙ vanish) public using (axis; cover; bound)

module Complement (u : Candidate) = From (NineClassification.stable u) (cube-axis u)

abstract
  small : ImageBound 4 (fst P₁₂)
  small = T.rec (isPropImageBound 4 (fst P₁₂)) (λ u →
    Complement.bound u 4
      (equivalence-bound (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2}))) (fin-bound 4))) exists

  kernel : K₁₂.BoundAt 4
  kernel = K₁₂.bound 4 (fst P₁₂) (λ _ x _ → J.Current.preimage (2 , refl) (1 , refl) x) small

  twelve : Upper {A 12} 256 (c 12)
  twelve = R₁₂.extend 64 4 (fst P₁₂) (R₁₂.via 64 thirteen)
    (λ _ x _ → J.Current.preimage (2 , refl) (1 , refl) x) small

  thirteen-low : Lower {A 12} 256 (c 12) → Lower {A 13} 64 (c 13)
  thirteen-low = K₁₂.via (c 13) 4 64 kernel (isFinSet→Discrete (Odd.finite 5 19))
