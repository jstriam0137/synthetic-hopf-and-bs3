{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EpsilonTriple where

-- The bracket ⟨η,2ν,ν⟩ meets the nonzero coset modulo ησ.
-- Every choice maps, up to sign, to 2Vν in the cone of η.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module TodaConeDetection where
  -- The two loop conventions for a triple Toda bracket differ by
  -- meridian reversal. Thus a nonzero coextension composite in Cf
  -- detects the bracket, independently of this sign.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (assoc; symDistr)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; invSusp; suspFun∙)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import SuspendedClasses using (pointed)
  import HigherStems.Toda as Toda
  import Epsilon
  open ST using (∣_∣₂)

  module At {m n : ℕ} {A D : Pointed₀} (f : S₊∙ (suc n) →∙ D)
    (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) (h : A →∙ S₊∙ (suc m)) where
    module B = Toda.Bracket f g h
    module C = PointedArrow f
    module On (p : B.LeftNull) (q : B.RightNull) where
      module L = Epsilon.CofiberFactorization f g h p q
      open L public using (v; lift)

      private
        compare : fst L.bottom ≡ (λ z → fst (B.representative p q) (invSusp z))
        compare i north = snd f i
        compare i south = pt D
        compare i (merid x j) = law i j
          where
          P = cong (λ u → fst u (fst h x)) p
          Q = cong (λ u → fst f (fst u x)) q
          law : PathP (λ t → snd f t ≡ pt D) (sym Q ∙ P) (sym (B.loop p q x))
          law = subst (λ u → PathP (λ t → snd f t ≡ pt D) (sym Q ∙ P) u)
            (assoc (sym (snd f)) (sym Q) P ∙ cong (_∙ P) (sym (symDistr Q (snd f)))
              ∙ sym (symDistr (sym P) (Q ∙ snd f)))
            (compPath-filler' (sym (snd f)) (sym Q ∙ P))

      abstract
        detects : isConnected 3 (typ C.Cofiber) →
          ∣ C.quotient ∘∙ B.representative p q ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
          ∣ v ∘∙ suspFun∙ (fst h) ∣₂ ≡ ∣ const∙ _ _ ∣₂
        detects con e = T.rec (ST.squash₂ _ _) (λ r →
          pointed con (v ∘∙ suspFun∙ (fst h)) (const∙ _ _)
            (sym L.factor ∙ congS (λ (k : Susp (typ A) → typ D) z → fst C.quotient (k z)) compare
              ∙ congS (λ (k : Susp∙ (typ A) →∙ C.Cofiber) z → fst k (invSusp z)) r)) (Iso.fun ST.PathIdTrunc₀Iso e)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (ν; module StableRight)
open import SuspensionComposition using (iterate)
open import SuspendedClasses using (normalize)
open import HigherStems.ScalarComposition using (degree; source-degree)
import ConeMarked as M
import ConeTestEta as Test
import EighthStem as Eight

open ST using (∣_∣₂)

g : S₊∙ 14 →∙ S₊∙ 11
g = M.ν₁₁ ∘∙ degree 13 2
h = ν 9
module Detection = TodaConeDetection.At M.η₁₀ g h
module B = Detection.B
module D = Eight.Cone

abstract
  twice : ∣ g ∣₂ ≡ pos 2 ℤ[ π'Gr 13 (S₊∙ 11) ]· ∣ M.ν₁₁ ∣₂
  twice = source-degree 13 2 M.ν₁₁

  exists : T.∥ B.Candidate ∥₁
  exists = B.from-null-classes (isContr→isProp (fourth-stem 4) _ _)
    (cong (fst pre) twice ∙ homPresℤ· pre ∣ M.ν₁₁ ∣₂ (pos 2)
      ∙ Chart.period 1 _ (sixth-stem 3) ∣ M.ν₁₁ ∘∙ h ∣₂)
    where
    pre : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 13 (S₊∙ 11)) (π'Gr 16 (S₊∙ 11))
    pre = StableRight.precompose 3 9 h (S₊∙ 11)

private
  C = M.Cη₁₀
  P = π'∘∙Hom 14 M.q
  by-last = StableRight.precompose 3 10 M.ν₁₅ C

  abstract
    reads : fst P D.V ≡ ∣ M.ν₁₂ ∣₂
    reads = T.rec (ST.squash₂ _ _) (λ { (v , p) →
      cong (fst P) (D.computes v p) ∙ cong ∣_∣₂ p }) M.lifts

    con : isConnected 11 (typ C)
    con = isConnectedCofib 9 (isConnectedFunCancel' (fst M.η₁₀) (λ _ → tt) 10
      (isConnected→isConnectedFun 11 (sphereConnected 10))
      (isConnected→isConnectedFun 10 (isConnectedSubtr 10 2 (sphereConnected 11))))

  module On (p : B.LeftNull) (q : B.RightNull) where
    module L = Detection.On p q
    abstract
      lifted : ∣ L.v ∣₂ ≡ pos 2 ℤ[ π'Gr 14 C ]· D.V
      lifted = Test.Covariant.On.mono M.η₁₀ {∣ L.v ∣₂} {pos 2 ℤ[ π'Gr 14 C ]· D.V}
        (cong ∣_∣₂ L.lift ∙ cong (fst (iterate 13 10 1)) twice
         ∙ homPresℤ· (iterate 13 10 1) ∣ M.ν₁₁ ∣₂ (pos 2)
         ∙ cong (pos 2 ℤ[ π'Gr 14 (S₊∙ 12) ]·_) (sym reads)
         ∙ sym (homPresℤ· P D.V (pos 2)))

      image : ∣ L.v ∘∙ suspFun∙ (fst h) ∣₂ ≡ D.double
      image = cong (λ z → ∣ L.v ∘∙ z ∣₂) (normalize 16 h)
        ∙ cong (fst by-last) lifted ∙ homPresℤ· by-last D.V (pos 2)

abstract
  detected : (x : B.Classes) → B.Member x → ¬ isInKer Eight.i₊ x
  detected x t z = T.rec isProp⊥ (λ { ((p , q) , e) →
    D.double-nonzero (sym (On.image p q) ∙ Detection.On.detects p q (isConnectedSubtr 3 8 con)
      (cong (fst Eight.i₊) e ∙ z)) }) t
