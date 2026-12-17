{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSection where

-- An order-four lift and the two independent kernel classes.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isMono→isInjective; compGroupHom)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimaryProjection using (Source)
open import ElevenStability using (Stable)
open import ThirdAxes using (up)
import ElevenComplete as C
open IsGroupHom

open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import PrimaryImage using (V; primary; killed)
open import PrimaryEpsilon using (ε₆)
open import SplitKernel using (Klein)
open import CyclicTests using (module Test)
open import BinaryExponent using (times)
import MuClassification as Mu
import PrimaryCosets
import JamesTest
import FiveClassification
import ThirdAxes

module A = Torsion Source (π'-comm 12 {A = S₊∙ 3}) 8
comm : Comm A.group
comm x y = kerGroup≡ A.scale (π'-comm 12 {A = S₊∙ 3} (fst x) (fst y))

f : GroupHom A.group Stable
fst f x = fst up (fst x)
snd f = makeIsGroupHom λ x y → pres· (snd up) (fst x) (fst y)

private
  module Z = GroupStr (snd Stable)
  W = π'Gr 13 (S₊∙ 5)

  two : (i : Fin 2) → Period 8 (ℤGroup/ 2) i
  two (0 , _) = toℕ-injective refl
  two (1 , _) = toℕ-injective refl
  two (2 , ())

  abstract
    dies : (v : fst V) (n : ℕ) → isInKer up (pos n ℤ[ Source ]· fst primary v)
    dies v n = homPresℤ· up (fst primary v) (pos n)
      ∙ cong (pos n ℤ[ Stable ]·_) (transport (sym (C.Two.kernel (fst primary v))) (killed v))
      ∙ rUnitℤ· Stable (pos n)

module At (c : Mu.Candidate) (u : fst V) (r : PrimaryCosets.Lifts u)
          (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module D = ThirdAxes.At c u r h p

  k : GroupHom Klein A.group
  fst k i = fst D.axes i , send {n = 8} D.axes i (≡-× (two (fst i)) (two (snd i)))
  snd k = makeIsGroupHom λ i j → kerGroup≡ A.scale (pres· (snd D.axes) i j)

  abstract
    ki : isInjective k
    ki i q = D.injective i (cong fst q)

    zero : (i : fst Klein) → isInKer f (fst k i)
    zero (i , j) = pres· (snd up) (D.L.map i) (D.R.map j)
      ∙ cong₂ Z._·_ (dies ε₆ (fst i)) (dies u (fst j)) ∙ Z.·IdL _

    covers : (x : fst A.group) → isInKer f x → isInIm k x
    covers x q = T.map (λ { (i , t) → i , kerGroup≡ A.scale t }) (D.cover 3 (fst x) (snd x) q)

  module Section (d : C.Candidate) (l : fst Source) (t : Period 8 Source l)
              (v : fst up l ≡ pos 2 ℤ[ Stable ]· fst d) where

    -- The fourth multiple is in the kernel. Its James invariant
    -- vanishes, and that invariant is injective on the kernel.
    abstract
      four : Period 4 Source l
      four = D.reflect 3 (pos 4 ℤ[ Source ]· l) (times Source 4 8 l t)
        (homPresℤ· up l (pos 4) ∙ cong (pos 4 ℤ[ Stable ]·_) v
          ∙ sym (multiply Stable (fst d) 4 2) ∙ C.Two.eight d)
        (homPresℤ· D.J.H l (pos 4) ∙ multiply W (fst D.J.H l) 2 2
          ∙ cong (pos 2 ℤ[ W ]·_) (FiveClassification.exponent (fst D.J.H l))
          ∙ rUnitℤ· W (pos 2))

    module M = Generated A.group (l , t) 3 (kerGroup≡ A.scale four)
    s = M.hom
    g = compGroupHom s f

    abstract
      projects : (i : Fin 4) → fst g i ≡ pos (fst i) ℤ[ Stable ]· (pos 2 ℤ[ Stable ]· fst d)
      projects i = homPresℤ· f (l , t) (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Stable ]·_) v

      nonzero : ¬ isInKer g (2 , tt)
      nonzero q = C.Two.nonzero (sym (C.Two.identity d) ∙ multiply Stable (fst d) 2 2
        ∙ sym (projects (2 , tt)) ∙ q)

    module Check = Test.For 3 (2 , tt) (2 , tt) tt g nonzero nonzero
    si : isInjective g
    si = isMono→isInjective g Check.mono
