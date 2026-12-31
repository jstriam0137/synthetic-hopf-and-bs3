{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarMirrorRead where

-- The two reverse brackets have the same image after a scalar
-- annihilating the stable π₁₁σ products.  The other indeterminacy
-- vanishes integrally by νπ₁₅ = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import SuspensionComposition using (S; raise; iterate; module Post)
import SpectrumDescent
import StableStems.Range
open import SuspensionThrough using (split)
open import NuStarMirrorSuspension using (X; Y; Z; up; down; module V)
import NuStarMirrorSuspension as Lift
import NuStarSuspension as N
import IndexedSuspensions as I
import RightSuspension
import TodaCoset
open IsGroupHom
open ST using (∣_∣₂)

initial = iterate 32 14 2
rise = compGroupHom initial (compGroupHom N.early (GroupEquiv→GroupHom (StableStems.Range.Stem.stabilize 18 26)))

abstract
  through : (x : fst X) → fst up (fst down x) ≡ fst rise x
  through x = sym (I.Classes.unpack 63 45 (fst (iterate 43 25 20) (fst down x))
      (fst up (fst down x)) (N.compare 42 25 20 (fst down x)))
    ∙ cong (fst (iterate 43 25 20)) (sym (I.Classes.unpack 43 25 (fst (iterate 32 14 11) x)
        (fst down x) (N.compare 31 14 11 x)))
    ∙ I.Classes.unpack 63 45 (fst (iterate 43 25 20) (fst (iterate 32 14 11) x))
      (fst N.up (fst initial x)) (sym (split 32 14 11 20 x)
        ∙ split 32 14 2 29 x ∙ N.compare 33 16 29 (fst initial x))
    ∙ N.through (fst initial x)

module For (σ : S 14 →∙ S 7) (ν : S 6 →∙ S 3) where
  module A = Lift.For σ ν
  open A.M using (H; E; K; module Target)
  private module C = TodaCoset.For H E K using (module Read; L; R; post; pre)
  module M = Target.Result
  private
    module R = RightSuspension.Along 35 42 25 K using (natural)
    H' = raise 6 3 22 ν
    H₄₃ = raise 6 3 39 ν
    a = iterate 43 25 17
    b = iterate 60 42 3
    abstract
      align : raise 28 25 17 H ≡ H₄₃
      align = cong (raise 28 25 17)
        (sym (I.Maps.unpack 28 25 H' H (I.combine 6 3 1 21 ν)))
        ∙ sym (I.Maps.unpack 45 42 H₄₃ (raise 28 25 17 H') (I.combine 6 3 22 17 ν))

      further : (y : fst Y) → fst up y ≡ fst b (fst a y)
      further y = I.Classes.unpack 63 45 (fst up y) (fst b (fst a y))
        (sym (N.compare 42 25 20 y) ∙ split 43 25 17 3 y)

  module With {G : Group₀} (d : GroupHom Z G)
      (left : (g : S 63 →∙ S 56) (u : π' 57 (S 45)) → isInKer d (ST.map (_∘∙ g) u))
      (right : (u : π' 61 (S 45)) → isInKer (π'∘∙Hom 60 H₄₃) u) where
    test = compGroupHom up d
    private
      module L = GroupStr (snd G)
      abstract
        before : (x : fst C.L) → isInKer test (fst C.pre x)
        before x = cong (fst d) (R.natural 20 x)
          ∙ left (suspMap 62 (raise 42 35 20 K)) (fst (SpectrumDescent.outer 35 25 20) x)

        after : (x : fst C.R) → isInKer test (fst C.post x)
        after x = cong (fst d) (further (fst C.post x)
          ∙ cong (fst b) (Post.natural 43 28 25 H 17 x
            ∙ cong (λ z → fst (π'∘∙Hom 60 z) (fst (iterate 43 28 17) x)) align
            ∙ right (fst (iterate 43 28 17) x)) ∙ pres1 (snd b))
          ∙ pres1 (snd d)

      module Read = C.Read test before after using (independent)

    abstract
      compare : Target.Result → (x : fst X) → A.Low.Member x →
        Σ[ z ∈ fst Z ] A.High.Triple.InBracket z × (fst d z ≡ fst d (fst rise x))
      compare t x m = fst up (fst (M.p t)) , A.forward _ (snd (M.p t)) ,
        cong (fst test) (M.law t) ∙ presinv (snd test) (fst (M.q t))
          ∙ cong L.inv (Read.independent (M.q t) (V.inv (fst down x) , A.reversed x m)
            ∙ presinv (snd test) (fst down x))
          ∙ GroupTheory.invInv G (fst test (fst down x)) ∙ cong (fst d) (through x)
