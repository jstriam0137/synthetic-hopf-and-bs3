{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenStructure where

-- The same marked chart on spheres and on every Postnikov
-- section retaining degree fifteen. The complementary group is
-- unchanged. The product ηκ is defined without a choice of chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupEquiv; compGroupEquiv; GroupEquivDirProd; invGroupEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import DyadicPowers using (module Op)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (from-base)
open import FifteenMark public using (ηκ; long-axis; short-axis; K; C; L; short)
import FifteenMark as M
import FifteenEta as Eta
import FifteenBinary as Base
import FifteenSections as Axes
open IsGroupHom

A = Stem.G 15 0
Model = DirProd C L
mark : fst Model
mark = short-axis , Op.1g L

private
  module Y = GroupStr (snd A)
  module B = Axes.Sphere 29
  module S = Axes.Along {A} idGroupEquiv
  abstract
    two : Op.twice A ηκ ≡ Y.1g
    two = cong (ηκ Y.·_) (sym (Y.·IdR _)) ∙ Eta.kappa-period

    lifted : fst (fst Base.splitting) (short , Op.1g L) ≡ ηκ
    lifted = sym (retEq e _)
      ∙ cong (invEq e) (B.read (fst e ηκ) T.∣ 1 , sym (pres· (snd up) ηκ ηκ)
          ∙ cong (fst e) two ∙ pres1 (snd up) ∣₁)
      ∙ retEq e ηκ
      where
      up : GroupEquiv A (Stem.G 15 29)
      up = Stem.stabilize 15 29
      e : fst A Cubical.Foundations.Equiv.≃ fst (Stem.G 15 29)
      e = fst up

module Along {X : Group₀} (e : GroupEquiv A X) where
  module R = Axes.Along e
  ηκ-at = fst (fst e) ηκ
  Marked = Σ[ h ∈ GroupEquiv Model X ] fst (fst h) mark ≡ ηκ-at

  abstract
    chart : T.∥ Marked ∥₁
    chart = T.map (λ { (j , b) →
      compGroupEquiv (GroupEquivDirProd j idGroupEquiv) R.chart ,
      cong (λ z → fst (fst R.chart) (z , Op.1g L)) b ∙ cong (fst (fst e)) lifted }) M.marked

    coordinate : fst R.binary ηκ-at ≡ short
    coordinate = sym (cong (fst R.binary) (cong (fst (fst e)) lifted))
      ∙ cong fst (retEq (fst R.chart) (short , Op.1g L))

    nonzero : ¬ (ηκ-at ≡ Op.1g X)
    nonzero p = M.live (sym coordinate ∙ cong (fst R.binary) p ∙ pres1 (snd R.binary))

    order : Op.twice X ηκ-at ≡ Op.1g X
    order = sym (pres· (snd e) ηκ ηκ) ∙ cong (fst (fst e)) two ∙ pres1 (snd e)

    indivisible : (x : fst X) → ¬ (Op.twice X x ≡ ηκ-at)
    indivisible x p = T.rec Empty.isProp⊥ (λ { (h , a) → impossible h a }) chart
      where
      twice : (v : fst (ℤGroup/ 2)) → Op.twice (ℤGroup/ 2) v ≡ (0 , tt)
      twice = ℤ/2-elim refl refl
      impossible : (h : GroupEquiv Model X) → fst (fst h) mark ≡ ηκ-at → Empty.⊥
      impossible h a = snotz (cong fst (cong (λ z → snd (fst z))
        (sym (retEq (fst h) mark) ∙ cong (invEq (fst h)) (a ∙ sym p)
          ∙ pres· (snd (invGroupEquiv h)) x x) ∙ twice (snd (fst (invEq (fst h) x)))))

module Sphere (k : ℕ) = Along (Stem.stabilize 15 k)
module Section (k : ℕ) = Along (from-base 15 k)
