{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenLeftEta where

-- The C₂ on S¹² is the image of η₁₂ acting on π₂₈(S¹³).
-- Move η across the lifted fifteenth stem after suspension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
import IndexedSuspensions as I

private module FifteenLeftInterchange where
  -- Move a fixed representative on S³ across a fifteenth-stem
  -- class before reading it at S⁴⁶. Separate suspension indices
  -- so that conversion need not unfold a long iterated suspension.
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; -π')
  open import SuspensionComposition using (iterate; raise; module Post; module Along)
  open import ReadSuspensions using (on-map)
  open import JoinInterchange using (normalize-many)
  open import SuspensionThrough using (split)
  import GradedInterchange as Sign
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)

  module At (a : S₊∙ 4 →∙ S₊∙ 3) where
    post = π'∘∙Hom 27 (raise 3 2 9 a)
    by-eta = Pre.With.At.by (raise 3 2 57 a) (S₊∙ 46)
    up = iterate 27 12 33
    module Swap (g : S₊∙ 57 →∙ S₊∙ 42) = Sign.Square.Raised 3 2 56 41 a g refl refl refl refl
      (fst (Along.ordinary 3 2 57 a)) (fst (Along.ordinary 3 2 42 a)) refl refl
      (normalize-many 3 2 58 a) (normalize-many 3 2 43 a)
    after = π'∘∙Hom 61 (raise 3 2 43 a)
    E = iterate 56 41 4
    F = iterate 56 41 5
    rise = iterate 27 11 34

    abstract
      sign : (y : π' 57 (S₊∙ 42)) → fst by-eta (fst E y) ≡ -π' 61 (fst after (fst F y))
      sign = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong (fst by-eta) (on-map 56 41 4 g) ∙ Swap.negative-sign g 346 refl
          ∙ cong (-π' 61) (cong (fst after) (sym (on-map 56 41 5 g)))

      swap : (x : π' 28 (S₊∙ 13)) → fst by-eta (fst up x) ≡ -π' 61 (fst rise (fst post x))
      swap x =
        let y = fst (iterate 27 12 29) x
        in cong (fst by-eta) (I.Classes.unpack 60 45 _ _ (split 27 12 29 4 x))
          ∙ sign y ∙ cong (-π' 61)
            (cong (fst after) (sym (I.Classes.unpack 61 46 _ _ (split 27 12 29 5 x)))
            ∙ cong (λ h → fst (π'∘∙Hom 61 h) (fst (iterate 27 12 34) x))
                (I.Maps.unpack 46 45 _ _ (I.combine 3 2 9 34 a))
            ∙ sym (Post.natural 27 12 11 (raise 3 2 9 a) 34 x))

open import Cubical.Data.Sum as Sum using ()

import Cubical.HITs.PropositionalTruncation as T

open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π'; -π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

open import SuspendedEtaChain using (η₃)
open import FifteenUpperKernel using (B₁₃)
open import SixteenCanonicalLine using (module Twelve)
open import SixteenLowerPassage using (A₁₂)
open import RhoEtaProduct using (by-eta; product)
import SixteenFiltrationLine as Line
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import StableStems.Range using (module Stem)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import FifteenThroughThirteen

open IsGroupHom

open FifteenLeftInterchange.At η₃ public using (post; up; swap; rise)
private
  e = compGroupEquiv FifteenThroughThirteen.stable (Stem.stabilize 15 29)

  abstract
    onto : isSurjective up
    onto x = T.∣ invEq (fst e) x ,
      sym (I.Classes.unpack 60 45 _ _ (I.through 15 0 29
        (fst (fst FifteenThroughThirteen.stable) (invEq (fst e) x))))
      ∙ secEq (fst e) x ∣₁

    generate : (x : fst B₁₃) → fst by-eta (fst up x) ≡ Line.generator →
      fst post x ≡ Twelve.generator
    generate x q = Twelve.unique _ (λ t → Line.nonzero
      (sym q ∙ swap x ∙ cong (-π' 61) (cong (fst rise) t ∙ pres1 (snd rise))
        ∙ GroupTheory.inv1g (Stem.G 16 28)))

    hit : isInIm post Twelve.generator
    hit = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (x , q) → x , generate x (cong (fst by-eta) q ∙ t) }) (onto v) }) product

abstract
  onto-left : isSurjective post
  onto-left x = Sum.rec
    (λ p → T.∣ 1π' 28 , pres1 (snd post) ∙ sym p ∣₁)
    (λ p → subst (isInIm post) (sym p) hit) (Twelve.cases x)

  image : -π' 61 (fst rise Twelve.generator) ≡ Line.generator
  image = T.rec (ST.squash₂ _ _) (λ { (v , t) → T.rec (ST.squash₂ _ _) (λ { (x , q) →
    let p = cong (fst by-eta) q ∙ t in
    cong (-π' 61) (cong (fst rise) (sym (generate x p))) ∙ sym (swap x) ∙ p }) (onto v) }) product
