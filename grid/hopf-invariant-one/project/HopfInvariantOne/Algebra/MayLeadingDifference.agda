{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayLeadingDifference where

-- Taking the leading E₂ class of a primitive whose boundary drops
-- two weights commutes with taking differences. This is an actual
-- quotient computation through d₀ cycles, E₁ classes and d₁ cycles.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.MayLeadingCycles as L
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MilnorBigraded as BG

map-minus : {A B : AbGroup ℓ-zero} (h : AbGroupHom A B) (a b : A .fst)
  → h .fst (AbGroupStr._-_ (A .snd) a b) ≡ AbGroupStr._-_ (B .snd) (h .fst a) (h .fst b)
map-minus {A} {B} h a b = IsGroupHom.pres· (h .snd) a (AbGroupStr.-_ (A .snd) b)
  ∙ cong (AbGroupStr._+_ (B .snd) (h .fst a)) (IsGroupHom.presinv (h .snd) b)

module Construction (d p n : ℕ) where
  private
    k = suc (suc p)
    u = suc n
    v = suc u
    w = suc v
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module H = A.Cohomology k u
    module Q = E₂.InDegree.Page d (suc p) n
    module Src = AbGroupStr (F.Filtered k v .snd)
    module Dst = AbGroupStr (F.Filtered p w .snd)
    module N = AbGroupStr (BG.N d w .snd)
  module From (a b : F.Filtered k v .fst) (z t : F.Filtered p w .fst)
    (da : BG.d d v .fst (a .fst) ≡ z .fst) (db : BG.d d v .fst (b .fst) ≡ t .fst) where
    difference : BG.d d v .fst ((a Src.- b) .fst) ≡ (z Dst.- t) .fst
    difference = map-minus (BG.d d v) (a .fst) (b .fst) ∙ cong₂ N._-_ da db
    module X = L.Construction.From d p n a z da
    module Y = L.Construction.From d p n b t db
    module Z = L.Construction.From d p n (a Src.- b) (z Dst.- t) difference
    first-class : H.class Z.first ≡ H.Hg._-_ (H.class X.first) (H.class Y.first)
    first-class = cong H.class (H.cycle≡ {x = Z.first} {y = H.Zg._-_ X.first Y.first}
      (map-minus (A.Quotient.classHom k v) a b)) ∙ map-minus H.classHom X.first Y.first
    second-class : Q.class Z.second ≡ Q.Hg._-_ (Q.class X.second) (Q.class Y.second)
    second-class = cong Q.class (Q.cycle≡ {x = Z.second} {y = Q.Zg._-_ X.second Y.second} first-class)
      ∙ map-minus Q.classHom X.second Y.second
