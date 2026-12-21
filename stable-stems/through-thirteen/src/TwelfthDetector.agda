{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthDetector where

-- A binary coordinate on π₂₄(S¹²) detecting the entire image of E₁₁
-- whenever E₁₀ is zero. The component of a nullhomotopy determines
-- the group homomorphism, since group homomorphisms form a set.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→∘)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupIso→GroupHom; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import SevenFibreHopf using (module Adj)
open import TwelfthLoopDescent using (Source; Target; inclusion; extend-over)
open import TwelfthLoopTest using (Z; test; binary; module Point)
import TwelfthLoopTest as Test
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Algebra.Group.Base using (Group₀)
import AdditiveAdjunction
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom; isPropIsInjective)
import WhiteheadComponent
open IsGroupHom

X = π'Gr 22 (S₊∙ 11)
Y = π'Gr 23 (S₊∙ 12)
E = suspMapπ'Hom {A = S₊∙ 11} 22
Zero = (x : fst (π'Gr 21 (S₊∙ 10))) → isInKer Test.E x

-- An injective test descends through a retract of the domain
-- and a change of coordinates on the target.
opaque
  transported : {G H L R D : Group₀}
    (up : GroupHom H G) (down : GroupHom G H)
    (section : (x : fst G) → fst up (fst down x) ≡ x)
    (E : GroupHom G L) (observe : GroupHom L R)
    (c : GroupEquiv D R) (read : GroupHom H R)
    (restriction : (x : fst G) → fst observe (fst E x) ≡ fst read (fst down x)) →
    isInjective read →
    isInjective (compGroupHom E (compGroupHom observe (GroupEquiv→GroupHom (invGroupEquiv c))))
  transported up down section E observe c read restriction inject x p =
    sym (section x) ∙ cong (fst up) (inject (fst down x)
      (sym (restriction x) ∙ sym (secEq (fst c) (fst observe (fst E x)))
       ∙ cong (fst (fst c)) p ∙ pres1 (snd c))) ∙ pres1 (snd up)

private
  module A = Adj (S₊∙ 10) 21
  module B = Adj (S₊∙ 11) 22
  module C = AdditiveAdjunction.On.At (Ω (S₊∙ 12)) 21
  twice = compGroupHom B.down (GroupIso→GroupHom C.adj)
  reduce = GroupEquiv→GroupHom (invGroupEquiv binary)
  Ext = Σ[ v ∈ (Target →∙ Z) ] v ∘∙ inclusion ≡ test

  module W = WhiteheadComponent.On test
  opaque
    extend : W.Null → Ext
    extend h = Point.map inclusion test v p , Point.agree inclusion test v p
      where
      a : Σ[ v ∈ (typ Target → typ Z) ] ((λ x → v (fst inclusion x)) ≡ fst test)
      a = extend-over (Tr.isOfHLevelTrunc 24) (fst test) (pt Z , h)
      v : typ Target → typ Z
      v = fst a
      p : (λ x → v (fst inclusion x)) ≡ fst test
      p = snd a

    down-E : (u : S₊∙ 23 →∙ S₊∙ 11) → fst B.down (fst E ∣ u ∣₂) ≡ ∣ toSuspPointed (S₊∙ 11) ∘∙ u ∣₂
    down-E u = cong (fst B.down) (cong ∣_∣₂ (bot□ {A = S₊∙ 11} 22 u))
      ∙ Iso.ret (fst B.adj) ∣ toSuspPointed (S₊∙ 11) ∘∙ u ∣₂

    triangle : (x : fst X) →
      fst twice (fst E x) ≡ fst (π'∘∙Hom 21 inclusion) (fst A.down x)
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (Iso.fun (fst C.adj)) (down-E u)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ x → Ω→∘ (toSuspPointed (S₊∙ 11)) u (fst (toSuspPointed (S₊∙ 22)) x)))

  module With (a : Ext) where
    v = fst a
    observe = compGroupHom twice (π'∘∙Hom 21 v)
    coordinate = compGroupHom observe reduce

    opaque
      restriction : (x : fst X) →
        fst observe (fst E x) ≡ fst (π'∘∙Hom 21 test) (fst A.down x)
      restriction x = cong (fst (π'∘∙Hom 21 v)) (triangle x) ∙ change (fst A.down x)
        where
        change : (u : fst (π'Gr 21 Source)) →
          fst (π'∘∙Hom 21 v) (fst (π'∘∙Hom 21 inclusion) u) ≡ fst (π'∘∙Hom 21 test) u
        change = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (sym (∘∙-assoc v inclusion f) ∙ cong (_∘∙ f) (snd a))

      detects : Zero → isInjective (compGroupHom E coordinate)
      detects gone = transported A.up A.down (Iso.sec (fst A.adj)) E observe binary
        (π'∘∙Hom 21 test) restriction (Test.injective gone)

Detector = Σ[ f ∈ GroupHom Y (ℤGroup/ 2) ] isInjective (compGroupHom E f)

opaque
  detector : Zero → Detector
  detector gone = ST.rec (isSetΣSndProp isSetGroupHom (λ f → isPropIsInjective (compGroupHom E f)))
    (λ h → With.coordinate (extend h) , With.detects (extend h) gone) W.component
