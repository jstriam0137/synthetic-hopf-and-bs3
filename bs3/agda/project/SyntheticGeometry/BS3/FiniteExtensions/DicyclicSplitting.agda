{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.DicyclicSplitting where

-- Actual central extensions of the native finite stabilizer groups.
-- Coefficients and lifts are extracted from ExtensionData; no splitting
-- or cohomological vanishing is assumed by either construction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Int using (fromNatℤ)
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.LatticeCoefficients as L
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicCorrections as D
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicRelators as Relators
import SyntheticGeometry.BS3.FiniteExtensions.ExtensionCompare as EC

module Quaternion {ℓE ℓA : Level} (e : ExtensionData S.Q16 ℓE ℓA)
  (x y : total e .fst) (px : proj e .fst x ≡ P.axial) (py : proj e .fst y ≡ P.edge-q) where
  private
    G = total e
    A = coeff e
    q = proj e
    k = vert e
    module G = C.Operations G
    module A = C.Operations (AbGroup→Group A)
    module Q = C.Operations S.Q16
    module Coefficients = L.Evaluate A
    module Compare = EC.Compare e
  reverse-word half-word : G .fst
  reverse-word = W.value G x y W.axial-conjugate
  half-word = W.value G x y W.axial-fourth
  native-reverse : W.value S.Q16 P.axial P.edge-q W.axial-conjugate ≡ Q.1g
  native-reverse = Relators.Quaternion.reverse
  native-half : W.value S.Q16 P.axial P.edge-q W.axial-fourth ≡ Q.1g
  native-half = Relators.Quaternion.half
  reverse-zero : q .fst reverse-word ≡ Q.1g
  reverse-zero = W.natural q x y W.axial-conjugate
    ∙ cong₂ (λ a b → W.value S.Q16 a b W.axial-conjugate) px py ∙ native-reverse
  half-zero : q .fst half-word ≡ Q.1g
  half-zero = W.natural q x y W.axial-fourth
    ∙ cong₂ (λ a b → W.value S.Q16 a b W.axial-fourth) px py ∙ native-half
  reverse-defect : Σ[ v ∈ A .fst ] k .fst v ≡ reverse-word
  reverse-defect = fiber-at-unit e reverse-word reverse-zero
  half-defect : Σ[ v ∈ A .fst ] k .fst v ≡ half-word
  half-defect = fiber-at-unit e half-word half-zero

  module Even (s t : A .fst)
    (hs : A._·_ s s ≡ reverse-defect .fst)
    (ht : A._·_ t t ≡ half-defect .fst) where
    private
      eval = Coefficients.pair s t
      lattice = compGroupHom eval k
      central : (v : L.Pair .fst) (g : G .fst)
        → G._·_ (lattice .fst v) g ≡ G._·_ g (lattice .fst v)
      central v = is-central e (eval .fst v)
      reverse : G._·_ (G.conjugate y x) x ≡ lattice .fst (2 , 0)
      reverse = sym (reverse-defect .snd)
        ∙ cong (k .fst) (sym (coefficient-twice ∙ hs))
        where
        coefficient-twice : eval .fst (2 , 0) ≡ A._·_ s s
        coefficient-twice = Coefficients.twice-first s t
      half : G._·_ y y ≡ G._·_ (lattice .fst (0 , 2)) (G.power x 4)
      half = G.recover-right (G._·_ y y) (G._·_ (G._·_ x x) (G._·_ x x))
          (k .fst (half-defect .fst)) (sym (half-defect .snd))
        ∙ cong₂ G._·_ (cong (k .fst) (sym (coefficient-twice ∙ ht))) (sym (G.power-four x))
        where
        coefficient-twice : eval .fst (0 , 2) ≡ A._·_ t t
        coefficient-twice = Coefficients.twice-second s t
      module Corrected = D.Quaternion lattice central x y reverse half using (hom; axial; edge; s; t)
    hom : GroupHom S.Q16 G
    hom = Corrected.hom
    first-projects : q .fst (hom .fst P.axial) ≡ P.axial
    first-projects = cong (q .fst) Corrected.axial
      ∙ Compare.shift-projects (eval .fst Corrected.s) x ∙ px
    second-projects : q .fst (hom .fst P.edge-q) ≡ P.edge-q
    second-projects = cong (q .fst) Corrected.edge
      ∙ Compare.shift-projects (eval .fst Corrected.t) y ∙ py
    projects : (b : S.Q16 .fst) → q .fst (hom .fst b) ≡ b
    projects = P.QuaternionComplete.on-generators S.Q16 (compGroupHom hom q) idGroupHom
      (λ { true → first-projects ; false → second-projects })
  split-if-even : (s t : A .fst)
    → A._·_ s s ≡ reverse-defect .fst → A._·_ t t ≡ half-defect .fst
    → Σ[ h ∈ GroupHom S.Q16 G ] ((b : S.Q16 .fst) → q .fst (h .fst b) ≡ b)
  split-if-even s t hs ht = Even.hom s t hs ht , Even.projects s t hs ht

module Diagonal {ℓE ℓA : Level} (e : ExtensionData S.Dic3 ℓE ℓA)
  (x y : total e .fst) (px : proj e .fst x ≡ P.diagonal) (py : proj e .fst y ≡ P.edge-d)
  (fourth : GroupStr._·_ (total e .snd) (GroupStr._·_ (total e .snd) y y)
    (GroupStr._·_ (total e .snd) y y) ≡ GroupStr.1g (total e .snd)) where
  private
    G = total e
    A = coeff e
    q = proj e
    k = vert e
    module G = C.Operations G
    module B = C.Operations S.Dic3
    module Coefficients = L.Evaluate A
    module Compare = EC.Compare e
  reverse-word half-word : G .fst
  reverse-word = W.value G x y W.axial-conjugate
  half-word = G._·_ (G._·_ y y) (G.inv (G.power x 3))
  reverse-zero : q .fst reverse-word ≡ B.1g
  reverse-zero = W.natural q x y W.axial-conjugate
    ∙ cong₂ (λ a b → W.value S.Dic3 a b W.axial-conjugate) px py
    ∙ Relators.Diagonal.reverse
  half-zero : q .fst half-word ≡ B.1g
  half-zero = IsGroupHom.pres· (q .snd) _ _
    ∙ cong₂ B._·_
      (IsGroupHom.pres· (q .snd) y y ∙ cong₂ B._·_ py py)
      (IsGroupHom.presinv (q .snd) (G.power x 3)
        ∙ cong B.inv (C.power-natural q x 3 ∙ cong (λ z → B.power z 3) px))
    ∙ Relators.Diagonal.half
  reverse-defect : Σ[ v ∈ A .fst ] k .fst v ≡ reverse-word
  reverse-defect = fiber-at-unit e reverse-word reverse-zero
  half-defect : Σ[ v ∈ A .fst ] k .fst v ≡ half-word
  half-defect = fiber-at-unit e half-word half-zero
  private
    eval = Coefficients.pair (reverse-defect .fst) (half-defect .fst)
    lattice = compGroupHom eval k
    central : (v : L.Pair .fst) (g : G .fst)
      → G._·_ (lattice .fst v) g ≡ G._·_ g (lattice .fst v)
    central v = is-central e (eval .fst v)
    reverse : G._·_ (G.conjugate y x) x ≡ lattice .fst (1 , 0)
    reverse = sym (reverse-defect .snd)
      ∙ cong (k .fst) (sym (Coefficients.first (reverse-defect .fst) (half-defect .fst)))
    half : G._·_ y y ≡ G._·_ (lattice .fst (0 , 1)) (G.power x 3)
    half = G.recover-right (G._·_ y y) (G.power x 3)
        (k .fst (half-defect .fst)) (sym (half-defect .snd))
      ∙ cong (λ z → G._·_ (k .fst z) (G.power x 3))
        (sym (Coefficients.second (reverse-defect .fst) (half-defect .fst)))
    module Corrected = D.Diagonal lattice central x y reverse half fourth using (hom; diagonal; edge)
  hom : GroupHom S.Dic3 G
  hom = Corrected.hom
  first-projects : q .fst (hom .fst P.diagonal) ≡ P.diagonal
  first-projects = cong (q .fst) Corrected.diagonal
    ∙ Compare.shift-projects (eval .fst (1 , 1)) x ∙ px
  edge-readback : hom .fst P.edge-d ≡ y
  edge-readback = Corrected.edge
  second-projects : q .fst (hom .fst P.edge-d) ≡ P.edge-d
  second-projects = cong (q .fst) edge-readback ∙ py
  projects : (b : S.Dic3 .fst) → q .fst (hom .fst b) ≡ b
  projects = P.DiagonalComplete.on-generators S.Dic3 (compGroupHom hom q) idGroupHom
    (λ { true → first-projects ; false → second-projects })
  split-from-four : Σ[ h ∈ GroupHom S.Dic3 G ] ((b : S.Dic3 .fst) → q .fst (h .fst b) ≡ b)
  split-from-four = hom , projects
