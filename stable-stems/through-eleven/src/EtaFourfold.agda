{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaFourfold where

-- A fourfold image with nonzero top at S⁷ detects the parity
-- of the class entering the exceptional boundary via σ₉.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; snotz; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion; inverse; Comm)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesCyclicImage using (module Argument)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open IsGroupHom

module Test {G B Y : Group₀} (commB : Comm B) (top : GroupHom G B)
  (e : GroupEquiv (ℤGroup/ 120) B) (s : GroupEquiv (ℤGroup/ 240) Y) where
  module C = Chart 119 B e
  module V = Chart 239 Y s
  module U = GroupStr (snd B)
  σ = V.generator
  read = compGroupHom top (Torsion.scale B commB 15)
  y = pos 60 ℤ[ B ]· C.generator

  abstract
    twice : (x : fst B) → pos 2 ℤ[ B ]· (pos 60 ℤ[ B ]· x) ≡ U.1g
    twice x = sym (multiply B x 2 60) ∙ C.period x

  module Detect {K : Group₀} (comm : Comm K) (i : GroupHom G K) (d : GroupHom Y K)
    (test : (v : fst G) → isInKer i v → isInKer read v)
    (a : fst G) (lifted : fst i a ≡ pos 15 ℤ[ K ]· fst d σ)
    (p : pos 4 ℤ[ B ]· fst read a ≡ U.1g) where
    private
      module Compare = Argument i read test
      module K = GroupStr (snd K)
      u = compGroupHom d (Torsion.scale K comm 15)
      abstract
        value : (z : fst Y) → Σ[ n ∈ ℕ ] pos n ℤ[ K ]· fst i a ≡ pos 15 ℤ[ K ]· fst d z
        value z = let n = fst (invEq (fst s) z) in n ,
          cong (pos n ℤ[ K ]·_) lifted ∙ sym (homPresℤ· u σ (pos n)) ∙ cong (fst u) (V.generates z)

    abstract
      impossible : (v : fst G) → fst top v ≡ pos 4 ℤ[ B ]· C.generator →
        (b : fst Y) → pos 60 ℤ[ Y ]· b ≡ GroupStr.1g (snd Y) → fst i v ≡ fst d b → ⊥
      impossible v h b t r = let
          sol = V.divide 59 4 refl b t
          z = fst sol
          (k , f) = value z
          arg = pos k ℤ[ G ]· (pos 4 ℤ[ G ]· a)
          w = Torsion.scale K comm 4
          c = homPresℤ· i v (pos 15) ∙ cong (pos 15 ℤ[ K ]·_) (r ∙ cong (fst d) (sym (snd sol)))
            ∙ homPresℤ· u z (pos 4) ∙ cong (fst w) (sym f) ∙ homPresℤ· w (fst i a) (pos k)
            ∙ sym (homPresℤ· i ((pos 4 ℤ[ G ]· a)) (pos k) ∙ cong (pos k ℤ[ K ]·_) (homPresℤ· i a (pos 4)))
          in snotz (C.detect 60 (sym (snd (inverse 2 1 15 7 refl) B y (twice C.generator))
            ∙ cong (pos 15 ℤ[ B ]·_) (U.·IdR _ ∙ multiply B C.generator 15 4
              ∙ cong (pos 15 ℤ[ B ]·_) (sym h))
            ∙ sym (homPresℤ· read v (pos 15)) ∙ Compare.transfer (pos 15 ℤ[ G ]· v) arg c
            ∙ homPresℤ· read (pos 4 ℤ[ G ]· a) (pos k) ∙ cong (pos k ℤ[ B ]·_)
              (homPresℤ· read a (pos 4) ∙ p) ∙ rUnitℤ· B (pos k)))
