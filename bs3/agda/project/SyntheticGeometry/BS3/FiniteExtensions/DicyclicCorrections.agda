{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.DicyclicCorrections where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int using (ℤ; negsuc; fromNatℤ)
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.LatticeCoefficients as L
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.Octahedral.Subgroups as S

module General {ℓV ℓG : Level} {V : Group ℓV} {G : Group ℓG}
  (k : GroupHom V G)
  (central : (v : V .fst) (g : G .fst)
    → GroupStr._·_ (G .snd) (k .fst v) g ≡ GroupStr._·_ (G .snd) g (k .fst v)) where
  private
    module V = C.Operations V
    module G = C.Operations G
  open CW.Weights k
  module T = Central central
  corrected-reverse : (x y : G .fst) (e s t : V .fst)
    → G._·_ (G.conjugate y x) x ≡ k .fst e
    → k .fst (V._·_ (W.value V s t W.axial-conjugate) e) ≡ G.1g
    → G.conjugate (G._·_ (k .fst t) y) (G._·_ (k .fst s) x)
        ≡ G.inv (G._·_ (k .fst s) x)
  corrected-reverse x y e s t reverse zero = G.invUniqueL
    (T.word refl refl W.axial-conjugate
      ∙ cong (G._·_ (k .fst (W.value V s t W.axial-conjugate))) reverse
      ∙ sym (IsGroupHom.pres· (k .snd) (W.value V s t W.axial-conjugate) e)
      ∙ zero)

  corrected-half : (x y : G .fst) (n : ℕ) (d s t : V .fst)
    → G._·_ y y ≡ G._·_ (k .fst d) (G.power x n)
    → k .fst (V.power s n) ≡ k .fst (V._·_ (V._·_ t t) d)
    → G.power (G._·_ (k .fst s) x) n ≡ G._·_ (G._·_ (k .fst t) y) (G._·_ (k .fst t) y)
  corrected-half x y n d s t half same = T.power refl n
    ∙ cong (λ u → G._·_ u (G.power x n)) same
    ∙ sym (concatenate (T.product refl refl) half)

  equal-coefficients : (r v w : V .fst) → k .fst r ≡ G.1g → v ≡ V._·_ r w
    → k .fst v ≡ k .fst w
  equal-coefficients r v w zero eq = cong (k .fst) eq
    ∙ IsGroupHom.pres· (k .snd) r w ∙ cong (λ u → G._·_ u (k .fst w)) zero ∙ G.·IdL _

module Quaternion {ℓ : Level} {G : Group ℓ} (k : GroupHom L.Pair G)
  (central : (v : L.Pair .fst) (g : G .fst)
    → GroupStr._·_ (G .snd) (k .fst v) g ≡ GroupStr._·_ (G .snd) g (k .fst v))
  (x y : G .fst)
  (reverse : GroupStr._·_ (G .snd) (C.Operations.conjugate G y x) x ≡ k .fst (2 , 0))
  (half : GroupStr._·_ (G .snd) y y ≡ GroupStr._·_ (G .snd) (k .fst (0 , 2)) (C.Operations.power G x 4)) where
  private module G = C.Operations G
  s t : L.Pair .fst
  s = negsuc 0 , 0
  t = negsuc 1 , negsuc 0
  module Rules = General k central
  private
    module Result = P.Quaternion G (G._·_ (k .fst s) x) (G._·_ (k .fst t) y)
      (Rules.corrected-half x y 4 (0 , 2) s t half refl)
      (Rules.corrected-reverse x y (2 , 0) s t reverse (IsGroupHom.pres1 (k .snd)))
  abstract
    hom : GroupHom S.Q16 G
    hom = Result.hom
    axial : hom .fst P.axial ≡ G._·_ (k .fst s) x
    axial = Result.first-readback
    edge : hom .fst P.edge-q ≡ G._·_ (k .fst t) y
    edge = Result.second-readback

module Diagonal {ℓ : Level} {G : Group ℓ} (k : GroupHom L.Pair G)
  (central : (v : L.Pair .fst) (g : G .fst)
    → GroupStr._·_ (G .snd) (k .fst v) g ≡ GroupStr._·_ (G .snd) g (k .fst v))
  (x y : G .fst)
  (reverse : GroupStr._·_ (G .snd) (C.Operations.conjugate G y x) x ≡ k .fst (1 , 0))
  (half : GroupStr._·_ (G .snd) y y ≡ GroupStr._·_ (G .snd) (k .fst (0 , 1)) (C.Operations.power G x 3))
  (fourth : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) y y) (GroupStr._·_ (G .snd) y y) ≡ GroupStr.1g (G .snd)) where
  open C.Operations G
  private
    e d rho s t : L.Pair .fst
    e = 1 , 0
    d = 0 , 1
    rho = 3 , 2
    s = 1 , 1
    t = 0 , 0
    cube = power x 3
  open CW.Weights k
  module Weigh = Central central
  module Rules = General k central
  conjugate-x : Weighted e (conjugate y x) (inv x)
  conjugate-x = sym (cancel-tail (conjugate y x) x) ∙ cong (_· inv x) reverse
  conjugate-cube : conjugate y cube ≡ k .fst (3 , 0) · inv cube
  conjugate-cube = C.power-natural (conjugation y) x 3
    ∙ Weigh.power conjugate-x 3 ∙ cong (k .fst (3 , 0) ·_) (power-inverse x 3)
  cube-inversion : cube ≡ k .fst (3 , 0) · inv cube
  cube-inversion = ·CancelL (k .fst d)
    (sym half ∙ sym (fixed-conjugate y (y · y) (·Assoc y y y))
      ∙ cong (conjugate y) half ∙ conjugate-product y (k .fst d) cube
      ∙ cong₂ _·_ (fixed-conjugate y (k .fst d) (sym (central d y))) conjugate-cube)
  sixth : cube · cube ≡ k .fst (3 , 0)
  sixth = cong (_· cube) cube-inversion ∙ cancel-inverse-tail (k .fst (3 , 0)) cube
  relation : k .fst rho ≡ 1g
  relation = sym (Weigh.product half half ∙ cong (k .fst (0 , 2) ·_) sixth
    ∙ sym (IsGroupHom.pres· (k .snd) (0 , 2) (3 , 0))) ∙ fourth
  private
    module Result = P.Diagonal G (k .fst s · x) (k .fst t · y)
      (Rules.corrected-half x y 3 d s t half
        (Rules.equal-coefficients rho (3 , 3) d relation refl))
      (Rules.corrected-reverse x y e s t reverse relation)
  abstract
    hom : GroupHom S.Dic3 G
    hom = Result.hom
    diagonal : hom .fst P.diagonal ≡ k .fst s · x
    diagonal = Result.first-readback
    edge : hom .fst P.edge-d ≡ y
    edge = Result.second-readback ∙ cong (_· y) (IsGroupHom.pres1 (k .snd)) ∙ ·IdL y
