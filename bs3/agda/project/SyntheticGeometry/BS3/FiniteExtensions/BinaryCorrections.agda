{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.BinaryCorrections where

-- Explicit original four-coordinate correction, using the checked
-- discrepancy relation and the literal binary triangle presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (pos; negsuc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.TriangleRewriting as Triangle
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.LatticeCoefficients as L
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicCorrections as D
import SyntheticGeometry.BS3.FiniteExtensions.OctahedralSchur as Schur

d e f rho sigma s t r : L.Four .fst
d = (pos 1 , pos 0 , pos 0) , pos 0
e = (pos 0 , pos 1 , pos 0) , pos 0
f = (pos 0 , pos 0 , pos 1) , pos 0
rho = (negsuc 7 , pos 12 , pos 3) , pos 0
sigma = (pos 0 , pos 1 , pos 0) , negsuc 1
s = (negsuc 2 , pos 4 , pos 1) , pos 1
t = (negsuc 2 , pos 4 , pos 1) , pos 0
r = (negsuc 11 , pos 16 , pos 4) , pos 4

include-triple : GroupHom L.Triple L.Four
include-triple = (λ w → w , pos 0) , makeIsGroupHom (λ _ _ → refl)

module Correction {ℓ : Level} {G : Group ℓ} (k : GroupHom L.Four G)
  (central : (v : L.Four .fst) (g : G .fst)
    → GroupStr._·_ (G .snd) (k .fst v) g ≡ GroupStr._·_ (G .snd) g (k .fst v))
  (a c z : G .fst)
  (a4 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) a a) (GroupStr._·_ (G .snd) a a) ≡ z)
  (c3 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) c c) c ≡ k .fst d)
  (ac2 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) a c) (GroupStr._·_ (G .snd) a c)
    ≡ GroupStr._·_ (G .snd) (k .fst e) z)
  (zz : GroupStr._·_ (G .snd) z z ≡ k .fst f)
  (za : GroupStr._·_ (G .snd) z a ≡ GroupStr._·_ (G .snd) a z)
  (zc : GroupStr._·_ (G .snd) z c ≡ GroupStr._·_ (G .snd) c z)
  (half : k .fst sigma ≡ GroupStr.1g (G .snd)) where
  open C.Operations G
  private
    module V = C.Operations L.Four
    module Weights = CW.Weights k
    module Weigh = Weights.Central central
    module Equal = D.General k central
    module SchurRelation = Schur.Relation (compGroupHom include-triple k)
      (λ v → central (include-triple .fst v)) a c z a4 c3 ac2 zz za zc
      using (binary-defect-relation)
  rho-zero : k .fst rho ≡ 1g
  rho-zero = SchurRelation.binary-defect-relation
  aa cc center : G .fst
  aa = k .fst s · a
  cc = k .fst t · c
  center = k .fst r · z

  adjusted-a4 : (aa · aa) · (aa · aa) ≡ center
  adjusted-a4 = Weigh.product (Weigh.product refl refl) (Weigh.product refl refl)
    ∙ cong (k .fst r ·_) a4
  adjusted-c3 : (cc · cc) · cc ≡ 1g
  adjusted-c3 = Weigh.product (Weigh.product refl refl) refl
    ∙ cong (k .fst (V._·_ (V._·_ t t) t) ·_) c3
    ∙ sym (IsGroupHom.pres· (k .snd) (V._·_ (V._·_ t t) t) d) ∙ rho-zero
  adjusted-ac : (aa · cc) · (aa · cc) ≡ center
  adjusted-ac = Weigh.product (Weigh.product refl refl) (Weigh.product refl refl)
    ∙ cong (k .fst weight ·_) ac2 ∙ ·Assoc (k .fst weight) (k .fst e) z
    ∙ cong (_· z) (sym (IsGroupHom.pres· (k .snd) weight e)
      ∙ Equal.equal-coefficients sigma (V._·_ weight e) r half refl)
    where
    weight = V._·_ (V._·_ s t) (V._·_ s t)

  zero-word : (w : W.Word) → k .fst (W.value L.Four rho sigma w) ≡ 1g
  zero-word w = W.natural k rho sigma w
    ∙ cong₂ (λ u v → W.value G u v w) rho-zero half ∙ W.unit-value G w
  adjusted-zz : center · center ≡ 1g
  adjusted-zz = Weigh.product refl refl ∙ cong (k .fst (V._·_ r r) ·_) zz
    ∙ sym (IsGroupHom.pres· (k .snd) (V._·_ r r) f)
    ∙ zero-word (W.product (W.product (W.square W.first) W.first) (W.inverse (W.fourth W.second)))
  adjusted-za : center · aa ≡ aa · center
  adjusted-za = Weigh.commute-shifts r s z a za refl
  adjusted-zc : center · cc ≡ cc · center
  adjusted-zc = Weigh.commute-shifts r t z c zc refl

  private
    module Result = Triangle.Words.Relations {G = G} aa cc center
      adjusted-a4 adjusted-c3 adjusted-ac adjusted-zz adjusted-za adjusted-zc
      using (binary-triangle-hom; binary-triangle-turn; binary-triangle-cycle)
  abstract
    hom : GroupHom B.binary-octahedral-group G
    hom = Result.binary-triangle-hom
    turn-readback : hom .fst B.a ≡ aa
    turn-readback = Result.binary-triangle-turn
    cycle-readback : hom .fst B.c ≡ cc
    cycle-readback = Result.binary-triangle-cycle
