{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRimGap where

-- The cofiber of S⁵ → ΩJ₂(S⁶) has a power of two as
-- exponent in degree twelve. The comparison with Ω²S⁷
-- lets us lift the entire odd part through double suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.JamesStage using (equivalence)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
open import CofibrePowers using (onto)
open import SixthRimBase using (module M; W; d; C; connected; module Q; module L)
open import MultipleLift using (Divides)
import TorsionLifts
import AdditiveAdjunction
import EtaAdjointBoundary
open IsGroupHom

B = π'Gr 13 (S₊∙ 7)
A = π'Gr 11 C
U = π'Gr 11 W
E = suspMapπ'Hom {A = S₊∙ 5} 11
E² = compGroupHom E (suspMapπ'Hom {A = S₊∙ 6} 12)
i = π'∘∙Hom 11 d

private
  module V = M.InDegree 12
  module J = AdditiveAdjunction.On.At M.stage
  b = GroupIso→GroupHom (J.adj 11)
  collapse = Q.A→B 11
  G = π'Gr 11 (S₊∙ 5)
  arm = π'∘∙Hom 11 L.cogap

  abstract
    natural : (x : fst (π'Gr 11 (S₊∙ 5))) →
      fst b (fst (M.Q.A→B 12) (fst E x)) ≡ fst i x
    natural = S.elim (λ _ → S.isSetPathImplicit) λ g →
      EtaAdjointBoundary.With.down g M.stage S.∣ M.bottom ∣₂
        ∙ cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

    same : (y : fst (π'Gr 11 (S₊∙ 5))) →
      fst (Q.fib→A 11) (fst (π'∘∙Hom 11 L.cogap) y) ≡ fst i y
    same = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

    killed : (x : fst (π'Gr 11 (S₊∙ 5))) → fst collapse (fst i x) ≡ Cubical.Homotopy.Group.Base.1π' 12
    killed x = Q.Im-fib→A⊂Ker-A→B 11 _ T.∣ fst (π'∘∙Hom 11 L.cogap) x , same x ∣₁

module At (low : Killed 2 (π'Gr 10 (S₊∙ 5))) (period : Killed 120 B) (div : Divides 15 E²) where
  private
    abstract
      lifts : (x : fst U) → isInIm i (pos 8 ℤ[ U ]· x)
      lifts x = let z = Iso.inv (fst (J.adj 11)) x in T.map (λ { (v , t , p) → v , sym (natural v)
        ∙ cong (fst b) (isoFunInjective (Cubical.Foundations.Equiv.equivToIso (fst equivalence))
          (fst (M.Q.A→B 12) (fst E v)) (pos 8 ℤ[ π'Gr 12 M.stage ]· z)
          (V.realize-bottom (fst E v) ∙ p ∙ sym (homPresℤ· V.realize z (pos 8))))
        ∙ homPresℤ· b z (pos 8) ∙ cong (pos 8 ℤ[ U ]·_) (Iso.sec (fst (J.adj 11)) x) })
        (TorsionLifts.lift E² 15 div (pos 8 ℤ[ B ]· fst V.realize z)
          (sym (multiply B (fst V.realize z) 15 8) ∙ period (fst V.realize z)))

  abstract
    gap : Killed 16 A
    gap x = multiply A x 8 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , e) →
      cong (pos 8 ℤ[ A ]·_) (sym e) ∙ sym (homPresℤ· collapse v (pos 8))
        ∙ T.rec (S.squash₂ _ _) (λ { (y , p) → cong (fst collapse) (sym p) ∙ killed y }) (lifts v) })
      (Q.Ker-B→fib⊂Im-A→B 10 _ (homPresℤ· (Q.B→fib 10) x (pos 2)
        ∙ onto (π'∘∙Hom 10 L.cogap) 2 low (post-surjective 10 L.cogap
          (isConnectedFunSubtr 12 2 _ (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected))) _))

-- In the next degree the kernel of the
-- previous double suspension controls the outgoing relative map.
abstract
  kernel : Killed 30 (π'Gr 11 (S₊∙ 5)) → Divides 15 E² →
    (x : fst (π'Gr 11 Q.fib)) → isInKer (Q.fib→A 11) x → Period 2 (π'Gr 11 Q.fib) x
  kernel small div x t = T.rec (S.squash₂ _ _) (λ { (v , p) →
    cong (pos 2 ℤ[ π'Gr 11 Q.fib ]·_) (sym p) ∙ send {n = 2} arm v
      (test v (sym (same v) ∙ cong (fst (Q.fib→A 11)) p ∙ t)) })
    (post-surjective 11 L.cogap (isConnectedFunSubtr 13 1 _
      (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected)) x)
    where
    test : (v : fst G) → isInKer i v → Period 2 G v
    test v h = T.rec (S.squash₂ _ _) (λ { (y , p) →
      cong (pos 2 ℤ[ G ]·_) (sym p) ∙ sym (multiply G y 2 15) ∙ small y })
      (TorsionLifts.kernel E² 15 div v (sym (V.realize-bottom (fst E v))
        ∙ cong (fst V.realize) (isoFunInjective (fst (J.adj 11)) _ _
          (natural v ∙ h ∙ sym (pres1 (snd b)))) ∙ pres1 (snd V.realize)))
