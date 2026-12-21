{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaPullback where

-- For x in π₁₆(S⁵), put s = stabilization of x, n = the ninth-stem
-- coordinate of xη₁₆.  Then nη² = 252s. Every compatible pair (s,n)
-- comes from a unique x, without choosing a ninth- or eleventh-stem chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; idGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import MuClassification using (C₂; Candidate; exists)
open import MuProduct using (Nine; by-η²; μη²; module EtaSquaredPlane)
open import NineClassification using (stable)
open import EleventhDescent using (A)
open import ElevenFive using (kernel)
open import ElevenStability using (stabilize; Stable; onto)
open import ElevenEtaPlane using (r; shift; killed; joint; module Plane)
open import ElevenCanonicalTwo using (candidate)
open import ElevenOrderEight using (nonzero)
open import ElevenToNine using (test)
import ElevenEtaIdentity
import ElevenEtaResidue as R
import ElevenResidue as Six
import ElevenComplete as C
import ElevenCoordinates
import ElevenFive
import GroupPullback
open IsGroupHom

private
  module Y = GroupStr (snd Stable)
  module F = GroupStr (snd C₂)
  module Half = Torsion Stable (π'-comm 22 {A = S₊∙ 13}) 252
  module Third = Torsion Six.C +ₘ-comm 3
  φ = compGroupHom Six.residue (compGroupHom Third.scale R.induced)

  module At (w : C.Root) where
    e = C.chart candidate w
    module G = Chart 503 Stable e
    g = G.generator

    opaque
      half : fst Half.scale g ≡ μη²
      half = sym (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 252))
        ∙ cong (fst (fst e)) (Chart.generates 503 (ℤGroup/ 504) idGroupEquiv (252 , tt))
        ∙ ElevenCoordinates.At.half candidate w

      one : fst φ g ≡ fst Half.scale g
      one = T.rec (Y.is-set _ _) compute (onto g)
        where
        compute : (Σ[ x ∈ fst A ] fst stabilize x ≡ g) → fst φ g ≡ fst Half.scale g
        compute (x , p) = cong (fst φ) (sym p) ∙ sym (R.along x)
          ∙ ElevenEtaIdentity.generator x full-order ∙ sym half
          where
          full-order : ¬ Period 252 A x
          full-order q = nonzero (sym half ∙ cong (fst Half.scale) (sym p)
            ∙ send {n = 252} stabilize x q)

      all : (y : fst Stable) → fst φ y ≡ fst Half.scale y
      all y = cong (fst φ) (sym (G.generates y)) ∙ homPresℤ· φ g m
        ∙ cong (m ℤ[ Stable ]·_) one ∙ sym (homPresℤ· Half.scale g m)
        ∙ cong (fst Half.scale) (G.generates y)
        where
        m : ℤ
        m = pos (fst (invEq (fst e) y))

opaque
  relation : (x : fst A) → pos 252 ℤ[ Stable ]· fst stabilize x ≡ fst by-η² (fst r x)
  relation x = sym (R.along x ∙ T.rec (Y.is-set _ _) (λ w → At.all w (fst stabilize x)) C.roots)

module Compatible = GroupPullback.Over Half.scale by-η²
private
  module S = Compatible.Square stabilize r relation
  module With (c : Candidate) where
    e = fst (stable c)
    module P = EtaSquaredPlane c

    opaque
      realize : (n : fst Nine) → isInKer by-η² n →
        Σ[ x ∈ fst A ] isInKer stabilize x × (fst r x ≡ n)
      realize n p = fst shift k , killed k , Plane.realize c i j
        ∙ cong (λ z → fst e (i , j , z)) (sym last) ∙ secEq e n
        where
        v : fst C₂ × fst C₂ × fst C₂
        v = invEq e n
        i j : fst C₂
        i = fst v
        j = fst (snd v)
        k : fst C₂ × fst C₂
        k = j F.· i , i
        last : snd (snd v) ≡ F.1g
        last = transport (P.kernel nonzero v) (cong (fst by-η²) (secEq e n) ∙ p)

chart : GroupEquiv A Compatible.product
chart = S.classify onto joint (λ n p → T.map (λ c → With.realize c n p) exists)

coordinates : (x : fst A) → fst (fst (fst chart) x) ≡ (fst stabilize x , fst r x)
coordinates x = refl
