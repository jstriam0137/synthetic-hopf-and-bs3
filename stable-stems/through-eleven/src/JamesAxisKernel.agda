{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesAxisKernel where

-- The relative class cannot be killed by a composite through the
-- third attaching sphere. A nullhomotopy in J₃ must therefore
-- involve a class in the fibre beyond the spherical image.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesInteger using (degree; u; G; U; normalized; number; axis)
open import StemSeven.JamesThirdCell using (Nonzero; boundary)
open import StemSeven.PrimaryAssembly using (james-nonzero)
open import StemSeven.JamesExplicitThree using (degree-three)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StableStems.TwoValues using (module Cyclic)
import StableStems.Third as Third
import StemSeven.JamesCyclicImage as Compare
import StemSeven.JamesReading as J
import StemSeven.JamesBoundary as D
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesLift as Lift
import StemSeven.EtaPre as Pre
open import FiveImage using (q; sphere; ν₁₁; z; Fibre; H)
open import JamesSphericalPair using (X; Z; Quiet; unit; split)
open import JamesRelativeAxis using (V; W; w; forget; module Read)

attaching = π'∘∙Hom 13 D.third-attaching

private
  open IsGroupHom
  module Reduce {V : Group₀} (h : GroupHom ℤGroup V) (nz : ¬ isInKer h (pos 1))
    (third : isInKer h (pos 3)) where
    module W = GroupStr (snd V)
    kernel : (z : ℤ) → isInKer (modulo 2) z → isInKer h z
    kernel z p = cong (fst h) (sym (snd c) ∙ ℤ·≡· (fst c) (pos 3))
      ∙ homPresℤ· h (pos 3) (fst c)
      ∙ cong (fst c ℤ[ V ]·_) third ∙ rUnitℤ· V (fst c)
      where c = modulo-zero-multiple 2 z p
    module A = Compare.Argument (modulo 2) h kernel

    divides : (z : ℤ) → isInKer h z → isInKer (modulo 2) z
    divides z p = check (fst (modulo 2) z) refl
      where
      check : (i : Fin 3) → i ≡ fst (modulo 2) z → isInKer (modulo 2) z
      check (0 , _) eq = sym eq ∙ toℕ-injective {k = 3} refl
      check (1 , _) eq = Empty.rec (nz (A.transfer (pos 1) z (toℕ-injective {k = 3} refl ∙ eq) ∙ p))
      check (2 , _) eq = Empty.rec (nz (sym (GroupTheory.invInv V _)
        ∙ cong W.inv (sym (presinv (snd h) (pos 1))
          ∙ A.transfer (negsuc 0) z (toℕ-injective {k = 3} refl ∙ eq) ∙ p) ∙ GroupTheory.inv1g V))
      check (suc (suc (suc _)) , r) eq = Empty.rec r

  from-deg = GroupEquiv→GroupHom (invGroupEquiv degree)
  δ = compGroupHom from-deg boundary

  abstract
    off-zero : Nonzero → ¬ isInKer δ (pos 1)
    off-zero nz p = nz (sym (cong (fst boundary)
      (cong (fst from-deg) (sym normalized) ∙ retEq (fst degree) u)) ∙ p)

    in-image : (v : fst G) → isInKer δ (fst number v)
    in-image v = cong (fst boundary) (retEq (fst degree) (fst axis v))
       ∙ B.L.Im-A→B⊂Ker-B→fib 9 _ PT.∣ v , refl ∣₁

    divisible : (v : fst G) → isInKer (modulo 2) (fst number v)
    divisible v = PT.rec (GroupStr.is-set (snd (ℤGroup/ 3)) _ _) (λ { (k , p , _) →
      Reduce.divides δ (off-zero james-nonzero) (cong (fst δ) (sym p) ∙ in-image k)
        (fst number v) (in-image v) }) degree-three

  pre = Pre.With.At.by (Third.generator 5) B.C
  times = Torsion.scale H (π'-comm 12 {A = B.C}) 8
  m = compGroupHom pre times
  module C = Cyclic 22 (Third.third-stem 6) ∣ ν₁₁ ∣₂ (Third.third-stem-at-one 6)

  abstract
    period : pos 24 ℤ[ H ]· z ≡ 1π' 14
    period = sym (homPresℤ· sphere ∣ ν₁₁ ∣₂ (pos 24))
      ∙ cong (fst sphere) (Chart.period 23 V (Third.third-stem 6) ∣ ν₁₁ ∣₂) ∙ pres1 (snd sphere)

    three : pos 3 ℤ[ H ]· w ≡ 1π' 14
    three = sym (multiply H z 3 16) ∙ multiply H z 2 24
      ∙ cong (pos 2 ℤ[ H ]·_) period ∙ rUnitℤ· H (pos 2)

    killed : (v : fst G) → isInKer m (fst axis v)
    killed v = cong (fst m) coord ∙ homPresℤ· m (pos 3 ℤ[ U ]· u) a
      ∙ cong (a ℤ[ H ]·_) base ∙ rUnitℤ· H a
      where
      a : ℤ
      a = fst (modulo-zero-multiple 2 (fst number v) (divisible v))
      r : fst U
      r = a ℤ[ U ]· (pos 3 ℤ[ U ]· u)
      d : GroupHom U ℤGroup
      d = GroupEquiv→GroupHom degree
      calc : fst d r ≡ fst number v
      calc = homPresℤ· d (pos 3 ℤ[ U ]· u) a ∙ cong (a ℤ[ ℤGroup ]·_)
        (homPresℤ· d u (pos 3) ∙ cong (pos 3 ℤ[ ℤGroup ]·_) normalized)
        ∙ sym (ℤ·≡· a (pos 3)) ∙ snd (modulo-zero-multiple 2 (fst number v) (divisible v))
      coord : fst axis v ≡ r
      coord = sym (retEq (fst degree) (fst axis v))
        ∙ cong (invEq (fst degree)) (sym calc) ∙ retEq (fst degree) r
      base : isInKer m (pos 3 ℤ[ U ]· u)
      base = cong (fst times) (homPresℤ· pre u (pos 3)) ∙ sym (multiply H z 8 3) ∙ period

  module At (f : X →∙ J.Q.fib) (over : Lift.project ∘∙ f ≡ D.third-attaching) where
    g = π'∘∙Hom 13 f
    total = compGroupHom (compGroupHom g q) times

    abstract
      projected : (v : fst V) → fst forget (fst g v) ≡ fst attaching v
      projected = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (sym (∘∙-assoc Lift.project f u) ∙ cong (_∘∙ u) over)

      eight : (v : fst V) → isInKer total v
      eight v = cong (fst total) (C.expand v) ∙ homPresℤ· total ∣ ν₁₁ ∣₂ (pos (C.coefficient v))
        ∙ cong (pos (C.coefficient v) ℤ[ H ]·_) base ∙ rUnitℤ· H (pos (C.coefficient v))
        where
        base : isInKer total ∣ ν₁₁ ∣₂
        base = cong (fst times) (cong ∣_∣₂ (sym (∘∙-assoc B.quote-bottom f ν₁₁))) ∙ killed ∣ f ∣₂

    module Test (l : B.C →∙ Z) (t : Quiet l) where
      module R = Read l t
      module CompareRead = Compare.Argument forget (compGroupHom q R.test) R.drop
      abstract
        vanishes : (x : fst Fibre) → fst q x ≡ w → (b : fst V) →
          fst forget x ≡ fst attaching b → isInKer R.test w
        vanishes x p b e = cong (fst R.test) (sym (snd (inverse 3 8 2 5 refl) H w three))
          ∙ homPresℤ· R.test (fst times w) (pos 2)
          ∙ cong (pos 2 ℤ[ W ]·_) (homPresℤ· R.test w (pos 8)
            ∙ cong (pos 8 ℤ[ W ]·_) (cong (fst R.test) (sym p)
              ∙ CompareRead.transfer x (fst g b) (e ∙ sym (projected b)))
            ∙ sym (homPresℤ· R.test (fst q (fst g b)) (pos 8))
            ∙ cong (fst R.test) (eight b) ∙ pres1 (snd R.test))
          ∙ rUnitℤ· W (pos 2)

abstract
  outside : (x : fst Fibre) → fst q x ≡ w → ¬ isInIm attaching (fst forget x)
  outside x p image = PT.rec isProp⊥ (λ { (b , e) →
    PT.rec2 isProp⊥ (λ { (f , a , _) (v , l , eq , t) →
      Read.nonzero l t v eq (At.Test.vanishes f a l t x p b (sym e)) })
      Lift.pointed-attaching-lift split }) image

import NineGeometricCover as Cover
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
open import HopfKernel.AttachmentKernel using (post-injective)

module Cell = Cover.K.LES
spherical = π'∘∙Hom 13 Cover.pointed-cover
read₂ = π'∘∙Hom 13 J.read-word

private
  read₃ = π'∘∙Hom 13 F.read-three

  abstract
    agrees : (x : π' 14 J.stage) → fst read₂ x ≡ fst read₃ (fst (Cell.A→B 13) x)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
      (cong (_∘∙ f) (sym N.read-agrees) ∙ ∘∙-assoc F.read-three N.include f)

    projects : (v : fst V) → fst (Cell.fib→A 13) (fst spherical v) ≡ fst attaching v
    projects = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
      (sym (∘∙-assoc (fst , refl) Cover.pointed-cover f) ∙ cong (_∘∙ f) Cover.project-cover)

-- The pointed cover is known to be 14-connected. This suffices
-- through π₁₃, one dimension short of a spherical lifting theorem.
abstract
  obstruction : (x : fst Fibre) → fst q x ≡ w → isInKer read₂ (fst forget x) →
    PT.∥ Σ[ y ∈ π' 14 Cell.fib ] (fst (Cell.fib→A 13) y ≡ fst forget x) ×
      (¬ isInIm spherical y) ∥₁
  obstruction x p null = PT.map (λ { (y , e) → y , e , λ image →
    outside x p (PT.map (λ { (v , t) → v , sym (projects v) ∙ cong (fst (Cell.fib→A 13)) t ∙ e }) image) })
    (Cell.Ker-A→B⊂Im-fib→A 13 _ (post-injective 13 F.read-three F.read-three-connected _
      (sym (agrees (fst forget x)) ∙ null)))
