{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRimFifteen where

-- In degree 15 the full double suspension onto π₁₇(S⁷) kills
-- the bottom contribution. One degree beyond excision, the extra
-- term comes from the bottom of S⁵ ∧ ΩC and is binary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedCofib; isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
open import CofibrePowers using (onto; module Cut; Power; along; based)
open import SixthRimBase using (module M; W; d; C; connected; high; module Q; module L)
import AdditiveAdjunction
import EtaAdjointBoundary
open IsGroupHom

open import Cubical.Foundations.Isomorphism using (isoToEquiv; compIso)
open import Cubical.HITs.Susp using (congSuspIso; congSuspEquiv)
open import Cubical.HITs.SmashProduct using (SuspSmashCommIso; _⋀_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import TripleSphereExact using (shift)
import SmashTwoSuspensions as Shift
import DesuspendPowers as B
import RimQuotient
A = π'Gr 14 C
U = π'Gr 14 W
E = suspMapπ'Hom {A = S₊∙ 5} 14
E² = compGroupHom E (suspMapπ'Hom {A = S₊∙ 6} 15)
i = π'∘∙Hom 14 d

private
  module V = M.InDegree 15
  module J = AdditiveAdjunction.On.At M.stage
  b = GroupIso→GroupHom (J.adj 14)
  collapse = Q.A→B 14
  G = π'Gr 14 (S₊∙ 5)
  arm = π'∘∙Hom 14 L.cogap

  abstract
    natural : (x : fst (π'Gr 14 (S₊∙ 5))) →
      fst b (fst (M.Q.A→B 15) (fst E x)) ≡ fst i x
    natural = S.elim (λ _ → S.isSetPathImplicit) λ g →
      EtaAdjointBoundary.With.down g M.stage S.∣ M.bottom ∣₂
        ∙ cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

    same : (y : fst (π'Gr 14 (S₊∙ 5))) →
      fst (Q.fib→A 14) (fst (π'∘∙Hom 14 L.cogap) y) ≡ fst i y
    same = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

    killed : (x : fst (π'Gr 14 (S₊∙ 5))) → fst collapse (fst i x) ≡ Cubical.Homotopy.Group.Base.1π' 15
    killed x = Q.Im-fib→A⊂Ker-A→B 14 _ T.∣ fst (π'∘∙Hom 14 L.cogap) x , same x ∣₁

  module R = RimQuotient.For (S₊∙ 5) (fst d)
  module H = Cut 13 5 10 refl L.cogap (sphereConnected 5)
    (isConnectedFunSubtr 11 3 _ (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected))
  shift₉ = shift 8 C
  smash₅ = compIso (SuspSmashCommIso {A = S₊∙ 4} {B = Ω C})
    (congSuspIso (compIso (SuspSmashCommIso {A = S₊∙ 3} {B = Ω C})
      (congSuspIso (compIso (SuspSmashCommIso {A = S₊∙ 2} {B = Ω C})
        (congSuspIso (Shift.For.two (Ω C)))))))

  abstract
    mixed : Killed 2 (π'Gr 9 C) → Power 13 2 (typ H.E.Y)
    mixed p = B.down 1 13 13 2
      (isConnectedCofib 13 {f = fst L.cogap} (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected))
      (12 , refl) (along 14 2 R.quotient (along 14 2 (congSuspEquiv (isoToEquiv smash₅))
        (B.raise 6 8 8 2 {X = Ω C} (isConnectedPath 10 high _ _) (7 , refl)
          (based 8 2 {X = Ω C} (isConnectedSubtr 2 8 (isConnectedPath 10 high _ _))
            (onto (GroupIso→GroupHom (invGroupIso shift₉)) 2 p
              (λ x → T.∣ Iso.fun (fst shift₉) x , Iso.ret (fst shift₉) x ∣₁))))))

    onto-d : isSurjective E² → isSurjective i
    onto-d sur x = let z = Iso.inv (fst (J.adj 14)) x in T.map (λ { (v , t) → v , sym (natural v)
      ∙ cong (fst b) (isoFunInjective (Cubical.Foundations.Equiv.equivToIso (fst (V.equiv (0 , refl))))
        (fst (M.Q.A→B 15) (fst E v)) z (V.realize-bottom (fst E v) ∙ t))
      ∙ Iso.sec (fst (J.adj 14)) x }) (sur (fst V.realize z))

abstract
  gap : Killed 2 (π'Gr 9 C) → Killed 2 (π'Gr 13 (S₊∙ 5)) → isSurjective E² → Killed 4 A
  gap low middle sur x = T.rec (S.squash₂ _ _) (λ { (v , t) → T.rec (S.squash₂ _ _)
    (λ { (y , p) → sym t ∙ cong (fst collapse) (sym p) ∙ killed y }) (onto-d sur v) })
    (Q.Ker-B→fib⊂Im-A→B 13 _ (homPresℤ· (Q.B→fib 13) x (pos 4)
      ∙ H.power 2 2 (based 13 2 {X = S₊∙ 5} (isConnectedSubtr 2 4 (sphereConnected 5)) middle)
        (mixed low) _))
