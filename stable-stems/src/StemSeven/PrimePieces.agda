{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PrimePieces where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.JamesDescent as J
import StemSeven.Parity as P

private
  module OddPart where
    -- Control the entire 15-torsion subgroup.  The two-sided comparisons
    -- do not assume any group order, exponent, or finite presentation.
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemSeven.Projection using (D₇; G; Projection; SphereFibre)
    open import StemSeven.OddKernel using (Source; kernel)

    Comm : Group₀ → Type₀
    Comm A = (x y : fst A) → GroupStr._·_ (snd A) x y ≡ GroupStr._·_ (snd A) y x

    module Torsion (A : Group₀) (comm : Comm A) where
      scale : GroupHom A A
      scale = (pos 15 ℤ[ A ]·_) , makeIsGroupHom (ℤ·isHom (pos 15) (Group→AbGroup A comm))
      group = kerGroup scale

    module Compare {A B : Group₀} (ca : Comm A) (cb : Comm B)
      (f : GroupHom A B)
      (kill : (x : fst A) → isInKer f x → pos 4 ℤ[ A ]· x ≡ GroupStr.1g (snd A))
      (cover : (y : fst B) → isInIm f (pos 4 ℤ[ B ]· y)) where
      module X = Torsion A ca
      module Y = Torsion B cb
      private
        module U = GroupStr (snd A)
        module V = GroupStr (snd B)
        open IsGroupHom
        fixed : (y : fst B) → pos 15 ℤ[ B ]· y ≡ V.1g → pos 4 ℤ[ B ]· (pos 4 ℤ[ B ]· y) ≡ y
        fixed y p = sym (multiply B y 4 4) ∙ cong (y V.·_) p ∙ V.·IdR y

      restriction : GroupHom X.group Y.group
      fst restriction (x , p) = fst f x ,
        sym (homPresℤ· f x (pos 15)) ∙ cong (fst f) p ∙ pres1 (snd f)
      snd restriction = makeIsGroupHom (λ x y → kerGroup≡ Y.scale (pres· (snd f) (fst x) (fst y)))

      abstract
        reflect : (x : fst A) → pos 15 ℤ[ A ]· x ≡ U.1g → isInKer f x → x ≡ U.1g
        reflect x p q = sym (cong (x U.·_) p ∙ U.·IdR x)
          ∙ multiply A x 4 4 ∙ cong (pos 4 ℤ[ A ]·_) (kill x q) ∙ rUnitℤ· A (pos 4)

        onto : isSurjective restriction
        onto (y , p) = T.map give (cover y)
          where
          give : (Σ[ a ∈ fst A ] fst f a ≡ pos 4 ℤ[ B ]· y)
            → Σ[ b ∈ fst X.group ] fst restriction b ≡ (y , p)
          give (a , q) = (pos 4 ℤ[ A ]· a , period) , kerGroup≡ Y.scale
            (homPresℤ· f a (pos 4) ∙ cong (pos 4 ℤ[ B ]·_) q ∙ fixed y p)
            where
            period : pos 15 ℤ[ A ]· (pos 4 ℤ[ A ]· a) ≡ U.1g
            period = sym (multiply A a 15 4) ∙ multiply A a 4 15 ∙ kill _
              (homPresℤ· f a (pos 15) ∙ cong (pos 15 ℤ[ B ]·_) q
              ∙ sym (multiply B y 15 4) ∙ multiply B y 4 15
              ∙ cong (pos 4 ℤ[ B ]·_) p ∙ rUnitℤ· B (pos 4))

      bij : BijectionIso X.group Y.group
      BijectionIso.fun bij = restriction
      BijectionIso.inj bij (x , p) q = kerGroup≡ X.scale (reflect x p (cong fst q))
      BijectionIso.surj bij = onto

      equivalence : GroupEquiv X.group Y.group
      equivalence = BijectionIsoToGroupEquiv bij

    module A = Torsion Source (π'-comm 10 {A = S₊∙ 5})
    module B = Torsion D₇ (π'-comm 12 {A = S₊∙ 7})
    module C = Torsion G (π'-comm 14 {A = S₊∙ 9})
    module First = Compare (π'-comm 10) (π'-comm 12) J.double kernel J.descend

    double : GroupEquiv A.group B.group
    double = First.equivalence

    module On (h : Projection) (s : SphereFibre h) where
      private
        module Q = P.On h s
        module Second = Compare (π'-comm 12) (π'-comm 14) P.double
          (λ x p → cong (pos 4 ℤ[ D₇ ]·_) (Q.mono x p) ∙ rUnitℤ· D₇ (pos 4))
          (λ y → T.map (λ { (u , p) → u , p ∙ sym (multiply G y 2 2) })
            (Q.doubles (pos 2 ℤ[ G ]· y)))

      upper : GroupEquiv B.group C.group
      upper = Second.equivalence

      four : GroupEquiv A.group C.group
      four = compGroupEquiv double upper

      computes : (x : fst A.group) → fst (fst (fst four) x) ≡ fst P.double (fst J.double (fst x))
      computes x = refl

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInIm)
open import StemSeven.Projection using (G; D₇; Projection; SphereFibre)
open import StemSeven.Reduction using (module GG)
open import StemSeven.Criteria using (FibreCalculation; Stem)
open import StemSeven.OddKernel using (Source; module U)

import StemSeven.Lower as L
import StemSeven.Cyclic120 as C

-- One lower-dimensional odd class. There is no condition on its
-- relationship to any of the Hopf projections.
Odd : Type₀
Odd = Σ[ a ∈ fst Source ] (pos 15 ℤ[ Source ]· a ≡ U.1g)
  × (¬ pos 5 ℤ[ Source ]· a ≡ U.1g) × (¬ pos 3 ℤ[ Source ]· a ≡ U.1g)

Two : Type₀
Two = Σ[ x ∈ fst G ] (¬ pos 120 ℤ[ G ]· x ≡ GG.1g)

module D = GroupStr (snd D₇)
module V = GroupStr (snd L.L)

module Given (o : Odd) where
  a = fst o
  b = fst J.double a
  c = fst L.four a
  point : fst L.L
  point = b , PT.∣ a , refl ∣₁

  private
    killed = fst (snd o)

  abstract
    period : pos 15 ℤ[ D₇ ]· b ≡ D.1g
    period = sym (homPresℤ· J.double a (pos 15)) ∙ cong (fst J.double) killed
      ∙ IsGroupHom.pres1 (snd J.double)

    reflects : (n : ℕ) → pos n ℤ[ D₇ ]· b ≡ D.1g → pos n ℤ[ Source ]· a ≡ U.1g
    reflects n p = OddPart.First.reflect _ (homPresℤ· OddPart.A.scale a (pos n)
      ∙ cong (pos n ℤ[ Source ]·_) killed ∙ rUnitℤ· Source (pos n))
      (homPresℤ· J.double a (pos n) ∙ p)

    by-three : ¬ pos 5 ℤ[ D₇ ]· b ≡ D.1g
    by-three p = fst (snd (snd o)) (reflects 5 p)

    by-five : ¬ pos 3 ℤ[ D₇ ]· b ≡ D.1g
    by-five p = snd (snd (snd o)) (reflects 3 p)

    period-L : pos 15 ℤ[ L.L ]· point ≡ V.1g
    period-L = Cubical.Data.Sigma.Σ≡Prop (isPropIsInIm J.double)
      (homPresℤ· L.incl point (pos 15) ∙ period)

    by-three-L : ¬ pos 5 ℤ[ L.L ]· point ≡ V.1g
    by-three-L p = by-three (sym (homPresℤ· L.incl point (pos 5)) ∙ cong fst p)

    by-five-L : ¬ pos 3 ℤ[ L.L ]· point ≡ V.1g
    by-five-L p = by-five (sym (homPresℤ· L.incl point (pos 3)) ∙ cong fst p)

  module On (h : Projection) (s : SphereFibre h) where
    private
      module Q = P.On h s
      -- Both 40·2 and 24·2 have small residues modulo fifteen.
      read : (n : ℕ) → pos n ℤ[ G ]· c ≡ GG.1g → pos n ℤ[ D₇ ]· b ≡ D.1g
      read n p = Q.mono _ (homPresℤ· P.double b (pos n) ∙ p)

      collapse : (n : ℕ) → pos n ℤ[ D₇ ]· b ≡ D.1g →
        pos (2 · n) ℤ[ D₇ ]· b ≡ D.1g
      collapse n p = multiply D₇ b 2 n ∙ cong (pos 2 ℤ[ D₇ ]·_) p ∙ rUnitℤ· D₇ (pos 2)

      shorten : (n : ℕ) → pos (n · 16) ℤ[ D₇ ]· b ≡ D.1g
        → pos n ℤ[ D₇ ]· b ≡ D.1g
      shorten n p = cong (pos n ℤ[ D₇ ]·_) (sym (cong (b D.·_) period ∙ D.·IdR b))
        ∙ sym (multiply D₇ b n 16) ∙ p

    abstract
      three : ¬ pos 40 ℤ[ G ]· c ≡ GG.1g
      three p = by-three (shorten 5 (collapse 40 (read 40 p)))

      five : ¬ pos 24 ℤ[ G ]· c ≡ GG.1g
      five p = by-five (shorten 3 (collapse 24 (read 24 p)))

-- Every abstract chart of the fibre supplies such a class, even
-- without a size hypothesis on the image of double suspension.
module Recover (e : FibreCalculation) where
  private
    module F = C.From D₇ e
    d = fst (fst e) (1 , tt)
    b = pos 8 ℤ[ D₇ ]· d
    v : fst OddPart.B.group
    v = b , sym (multiply D₇ d 15 8) ∙ F.period d
    u = invEq (fst OddPart.double) v
    a = fst u
    lift-path : fst J.double a ≡ b
    lift-path = cong fst (secEq (fst OddPart.double) v)
    transfer : (n : ℕ) → pos n ℤ[ Source ]· a ≡ U.1g
      → pos (n · 8) ℤ[ D₇ ]· d ≡ D.1g
    transfer n p = multiply D₇ d n 8 ∙ cong (pos n ℤ[ D₇ ]·_) (sym lift-path)
      ∙ sym (homPresℤ· J.double a (pos n)) ∙ cong (fst J.double) p
      ∙ IsGroupHom.pres1 (snd J.double)

  odd : Odd
  odd = a , snd u , (λ p → F.third (transfer 5 p)) , (λ p → F.fifth (transfer 3 p))
