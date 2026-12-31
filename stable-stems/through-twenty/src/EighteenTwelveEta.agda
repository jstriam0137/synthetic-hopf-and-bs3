{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveEta where

-- A desuspension of a double has even H₁₂. Indeed its product
-- with η suspends to zero, hence is killed by H on the next
-- diagonal. Odd multiples of σ are detected by that product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import MarkedSixth using (sixth-stem)
import StemSeven.TorsionTransfer
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (module Product; η)
open import ThreeByThree using (send; Period)
open import EighteenTwelveDouble
open import EighteenTwelveScalar using (vanishes; module Next)
open import TwelfthTen using ()
open TwelfthTen.Division
open import EighteenMiddleColumns using () renaming (module Twelve to Top)
import StableStems.Range
import MarkedProducts
import JamesInvariant
import RightSuspension
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

double = compGroupHom E₁₁ E₁₂
private
  module N = JamesInvariant.With 9 26 (2 , refl) (1 , refl) (η 24) (1 , refl) (0 , refl) using (natural)
  module B = RightSuspension.Along 28 29 11 (η 26) using (after; by; natural)
  module M = Product 8 16 (σ 1) (η 14) using (stabilize)
  module S = MarkedProducts.SigmaEta.At (Stem.stabilize 8 11)
  module O = Parity (Stem.G 8 11) S.class S.nonzero S.twice using (halve)
  module D = Exchange H₁₂ E₁₂ using (descend)
  pre = Pre.With.At.by (η 24) (S₊∙ 21)

  abstract
    mark : fst pre C.generator ≡ S.class
    mark = cong (fst pre) (seventh-stem-at-one 12) ∙ M.stabilize 11

    two : (x : fst A₁₃) → Period 2 (Cubical.Homotopy.Group.Base.π'Gr 31 (S₊∙ 13)) (fst (B.after 1) x)
    two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (π'∘∙Hom 31 g) ∣ η 28 ∣₂ (Chart.period 1 _ (first 28) _)

    read : (u : fst A₁₂) (v : fst A₁₃) → fst E₁₂ u ≡ pos 2 ℤ[ A₁₃ ]· v →
      isInKer pre (fst H₁₂ u)
    read u v p = sym (N.natural u) ∙ vanishes (fst B.by u)
      (B.natural 1 u ∙ cong (fst (B.after 1)) p ∙ homPresℤ· (B.after 1) v (pos 2) ∙ two v)

    even : (x : fst J.Z) → isInKer pre x → Σ[ k ∈ ℕ ] pos k ℤ[ J.Z ]· twice-σ ≡ x
    even x p =
      let n = fst (invEq (fst (seventh-stem 12)) x)
          k , eq = O.halve n (cong (pos n ℤ[ Next.Z ]·_) (sym mark) ∙
            sym (homPresℤ· pre C.generator (pos n)) ∙ cong (fst pre) (C.generates x) ∙ p)
      in k , sym (multiply J.Z C.generator k 2)
        ∙ cong (λ j → pos j ℤ[ J.Z ]· C.generator) (sym eq) ∙ C.generates x

    correct : (u : fst A₁₂) → isInKer pre (fst H₁₂ u) → isInIm double (fst E₁₂ u)
    correct u h = T.rec T.squash₁ (λ { (k , q) →
      let m , p = even (fst H₁₂ u) h
          t = k ℤ[ A₁₂ ]· wσ
      in D.descend E₁₁ J.exact u (pos m ℤ[ A₁₂ ]· t)
        (homPresℤ· H₁₂ t (pos m) ∙ cong (pos m ℤ[ J.Z ]·_) (homPresℤ· H₁₂ wσ k ∙ q) ∙ p)
        (homPresℤ· E₁₂ t (pos m) ∙ cong (pos m ℤ[ A₁₃ ]·_)
          (homPresℤ· E₁₂ wσ k ∙ cong (k ℤ[ A₁₃ ]·_) killed ∙ rUnitℤ· A₁₃ k)
          ∙ rUnitℤ· A₁₃ (pos m)) }) twice

abstract
  descend : (x : fst A₁₃) → isInIm double (pos 2 ℤ[ A₁₃ ]· x)
  descend x = T.rec T.squash₁ (λ { (u , t) → subst (isInIm double) t
    (correct u (read u x t)) }) (Top.exact _ (homPresℤ· Top.H x (pos 2)
       ∙ Chart.period 1 _ (sixth-stem 15) _))

  even-at-kernel : (u : fst A₁₂) → isInKer E₁₂ u → Period 120 J.Z (fst H₁₂ u)
  even-at-kernel u p =
    let k , q = even (fst H₁₂ u) (read u (1π' 31) (p ∙ sym (rUnitℤ· A₁₃ (pos 2))))
        m = StemSeven.TorsionTransfer.Torsion.scale J.Z (π'-comm 26 {A = S₊∙ 21}) k
    in cong (pos 120 ℤ[ J.Z ]·_) (sym q)
      ∙ send {n = 120} m twice-σ (sym (multiply J.Z C.generator 120 2) ∙ C.period _)

-- Killing η on the right is enough for the second desuspension.
-- In particular, this applies to composites ending in ν.
by-η = B.after 1

abstract
  through : (x : fst A₁₃) → isInKer Top.H x → isInKer by-η x → isInIm double x
  through x p z = T.rec T.squash₁ (λ { (v , t) → subst (isInIm double) t
    (correct v (sym (N.natural v) ∙ vanishes (fst B.by v)
      (B.natural 1 v ∙ cong (fst by-η) t ∙ z))) }) (Top.exact x p)
