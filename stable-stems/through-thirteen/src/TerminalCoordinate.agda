{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TerminalCoordinate where

-- The marked integral chart supplies an actual ternary coordinate
-- for the full bracket. No enumeration of nullhomotopies is necessary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import TerminalReadout using (G)
open import PolarizedBracket using (module V; selected)
open import TerminalOrder using (Nonzero; read; residue)
open import CubicMarked using (module Integral)
import CyclicTests

private
  abstract
    e : Cubical.Algebra.Group.Morphisms.GroupEquiv (ℤGroup/ 504) G
    e = Integral.stable 5
  module X = GroupStr (snd G)
  module C = Chart 503 G e
  scale = Torsion.scale G (π'-comm 27 {A = S₊∙ 18}) 168
  y = fst scale C.generator
  module Test = CyclicTests.Test 2 (1 , tt) (1 , tt)
  abstract
    three : pos 3 ℤ[ G ]· y ≡ X.1g
    three = sym (multiply G C.generator 3 168) ∙ C.period C.generator

    live : ¬ (pos 1 ℤ[ G ]· y ≡ X.1g)
    live z = snotz (C.detect 168 (sym (X.·IdR y) ∙ z))

  module Axis = Generated G y 2 three

  abstract
    injective : isMono Axis.hom
    injective = Test.For.mono tt Axis.hom live live

coordinate : fst G → Fin 3
coordinate x = pos (fst (invEq (fst e) x)) ℤ[ ℤGroup/ 3 ]· fone

index : Fin 3
index = coordinate selected

abstract
  represents : (x : fst G) → Axis.map (coordinate x) ≡ pos 168 ℤ[ G ]· x
  represents x = homPresℤ· Axis.hom fone i ∙ cong (i ℤ[ G ]·_) (X.·IdR y)
    ∙ sym (homPresℤ· scale C.generator i) ∙ cong (fst scale) (C.generates x)
    where
    i : Cubical.Data.Int.Base.ℤ
    i = pos (fst (invEq (fst e) x))

  member : (x : fst G) → V.Member x ≡ (coordinate x ≡ index)
  member x = read x ∙ hPropExt (X.is-set _ _) (GroupStr.is-set (snd (ℤGroup/ 3)) _ _)
    (λ p → injective {coordinate x} {index} (represents x ∙ p ∙ sym (represents selected)))
    (λ p → sym (represents x) ∙ cong Axis.map p ∙ represents selected)

  zero : V.Member (1π' 29) ≡ (fzero ≡ index)
  zero = member _ ∙ cong (_≡ index) (injective {coordinate X.1g} {fzero}
    (represents X.1g ∙ rUnitℤ· G (pos 168)))

  exclude : ¬ (fzero ≡ index) → Nonzero
  exclude nz p = nz (transport zero p)

decision : Dec Nonzero
decision = decide (discreteFin fzero index)
  where
  decide : Dec (fzero ≡ index) → Dec Nonzero
  decide (yes p) = no (λ h → h (transport (sym zero) p))
  decide (no h) = yes (exclude h)
