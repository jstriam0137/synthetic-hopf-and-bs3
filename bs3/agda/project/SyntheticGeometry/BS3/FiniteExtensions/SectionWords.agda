{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.SectionWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW
import SyntheticGeometry.BS3.FiniteExtensions.ExtensionCompare as EC

module Read {ℓB ℓE ℓA : Level} {B : Group ℓB} (e : ExtensionData B ℓE ℓA)
  (h : GroupHom B (total e)) (right : (b : B .fst) → proj e .fst (h .fst b) ≡ b)
  (a b : B .fst) (x y : total e .fst)
  (px : proj e .fst x ≡ a) (py : proj e .fst y ≡ b) where
  private
    G = total e
    A = AbGroup→Group (coeff e)
    q = proj e
    k = vert e
    module B = C.Operations B
    module G = C.Operations G
    module Compare = EC.Compare e
    module Weights = CW.Weights k
    module Central = Weights.Central (is-central e)
  first second : coeff e .fst
  first = Compare.compare x (h .fst a) (px ∙ sym (right a)) .fst
  second = Compare.compare y (h .fst b) (py ∙ sym (right b)) .fst
  first-weight : Weights.Weighted first x (h .fst a)
  first-weight = Compare.compare x (h .fst a) (px ∙ sym (right a)) .snd
  second-weight : Weights.Weighted second y (h .fst b)
  second-weight = Compare.compare y (h .fst b) (py ∙ sym (right b)) .snd
  read : (w : W.Word) → W.value B a b w ≡ B.1g
    → W.value G x y w ≡ k .fst (W.value A first second w)
  read w neutral = Central.word first-weight second-weight w
    ∙ cong (G._·_ (k .fst (W.value A first second w)))
      (sym (W.natural h a b w) ∙ cong (h .fst) neutral ∙ IsGroupHom.pres1 (h .snd))
    ∙ G.·IdR (k .fst (W.value A first second w))
  coefficient : ((u v : coeff e .fst) → k .fst u ≡ k .fst v → u ≡ v)
    → (w : W.Word) → W.value B a b w ≡ B.1g
    → (v : coeff e .fst) → k .fst v ≡ W.value G x y w
    → v ≡ W.value A first second w
  coefficient faithful w neutral v value = faithful v _ (value ∙ read w neutral)
