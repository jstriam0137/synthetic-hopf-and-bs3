{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaTwoBottom where

-- The first coordinate dies after applying the suspended complex
-- Hopf map again. Indeed η₃³ is a double in π₆(S³), while the last
-- factor in its composite comes from the binary group π₁₁(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (suc; snotz)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.QuaternionicBoundary using (six-three)
open import StableStems.ClassicalLow using () renaming (first to stable-first)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import SuspendedEtaChain using (η₃; η₄; η₅; η-chain)
open import SuspensionComposition using (iterate; raise; module Post)
open import HopfLiftDesuspension using (suspend-composite-at; lift-over-sphere)
open import LowClassification using (eleven-three; eleven-two)
open import ThreeImage using (bottom)
open import NineGeometricKernel using (b)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

post = π'∘∙Hom 12 HopfMap
E = suspMapπ'Hom {A = S₊∙ 2} 12
next = compGroupHom post E

private
  C = ℤGroup/ 12
  G = π'Gr 5 (S₊∙ 3)
  K = π'Gr 13 (S₊∙ 3)
  D = π'Gr 10 (S₊∙ 3)
  abstract
    halve : (i : fst C) → Period 2 C i → Σ[ j ∈ fst C ] pos 2 ℤ[ C ]· j ≡ i
    halve (0 , _) p = (0 , tt) , refl
    halve (1 , _) p = Empty.rec (snotz (cong fst p))
    halve (2 , _) p = Empty.rec (snotz (cong fst p))
    halve (3 , _) p = Empty.rec (snotz (cong fst p))
    halve (4 , _) p = Empty.rec (snotz (cong fst p))
    halve (5 , _) p = Empty.rec (snotz (cong fst p))
    halve (6 , _) p = (3 , tt) , refl
    halve (7 , _) p = Empty.rec (snotz (cong fst p))
    halve (8 , _) p = Empty.rec (snotz (cong fst p))
    halve (9 , _) p = Empty.rec (snotz (cong fst p))
    halve (10 , _) p = Empty.rec (snotz (cong fst p))
    halve (11 , _) p = Empty.rec (snotz (cong fst p))
    halve (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))))) , p) _ = Empty.rec p

    twice : Period 2 G ∣ η-chain ∣₂
    twice = send (π'∘∙Hom 5 η₃) _ (send (π'∘∙Hom 5 η₄) ∣ η₅ ∣₂
      (Chart.period 1 (π'Gr 5 (S₊∙ 5)) (stable-first 2) _))

    half : Σ[ v ∈ fst G ] pos 2 ℤ[ G ]· v ≡ ∣ η-chain ∣₂
    half = let (i , p) = halve _ (send (GroupEquiv→GroupHom (invGroupEquiv six-three)) _ twice)
      in fst (fst six-three) i , sym (homPresℤ· (GroupEquiv→GroupHom six-three) i (pos 2))
          ∙ cong (fst (fst six-three)) p ∙ secEq (fst six-three) _

  module At (g : S₊∙ 11 →∙ S₊∙ 3) where
    β = raise 10 2 2 g
    γ = suspMap 12 β
    by = Pre.With.At.by β (S₊∙ 3)
    abstract
      binary : (v : fst G) → Period 2 K (fst by v)
      binary = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        send (π'∘∙Hom 13 u) ∣ γ ∣₂ (send (iterate 10 2 3) ∣ g ∣₂ (Chart.period 1 D eleven-three _))

      null : ∣ η-chain ∘∙ γ ∣₂ ≡ 1π' 14
      null = cong (fst by) (sym (snd half)) ∙ homPresℤ· by (fst half) (pos 2) ∙ binary (fst half)

      triple : fst next (fst bottom (fst (iterate 10 1 1) ∣ HopfMap ∘∙ g ∣₂)) ≡ 1π' 14
      triple = cong ∣_∣₂
        (suspend-composite-at 2 12 HopfMap _
        ∙ cong (η₃ ∘∙_) (cong (suspMap 12) (suspend-composite-at 2 11 HopfMap _)
          ∙ suspend-composite-at 3 12 η₃ _
          ∙ cong (η₄ ∘∙_) (cong (suspMap 12) (cong (suspMap 11) (suspend-composite-at 2 10 HopfMap g)
            ∙ suspend-composite-at 3 11 η₃ _) ∙ suspend-composite-at 4 12 η₄ _))
        ∙ sym (∘∙-assoc η₃ (η₄ ∘∙ η₅) γ ∙ cong (η₃ ∘∙_) (∘∙-assoc η₄ η₅ γ)))
        ∙ null

  abstract
    all : (x : π' 11 (S₊∙ 2)) → fst next (fst bottom (fst (iterate 10 1 1) x)) ≡ 1π' 14
    all = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      let (u , p) = lift-over-sphere 8 f in
      cong (λ z → fst next (fst bottom (fst (iterate 10 1 1) ∣ z ∣₂))) (sym p) ∙ At.triple u

abstract
  first : fst next (fst bottom b) ≡ 1π' 14
  first = all (fst (fst eleven-two) (1 , tt))
