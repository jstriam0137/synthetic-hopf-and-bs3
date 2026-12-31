{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimGapLift where

-- The cofiber exponent controls lifting in degree 18 by ordinary
-- excision. One degree higher a single extra factor of two suffices.

open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected

private module RimGapJoin where
  -- At the first degree outside the usual Blakers–Massey range
  -- only the bottom of the join with the looped cofiber survives.
  open import Cubical.Foundations.Prelude hiding (J)
  open import Cubical.Foundations.Function using (idfun)
  open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  open import Cubical.HITs.Susp using (Susp; Susp^'; congSuspIso; congSuspEquiv)
  open import Cubical.HITs.SmashProduct using (_⋀_; SuspSmashCommIso; SmashJoinIso)
  open import Cubical.HITs.Join using (join; join→; inl)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso; GroupIso→GroupHom)
  open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
  open import HopfKernel.AttachmentKernel using (post-surjective)
  open import StemSeven.NineRunExcision using (up-exp)
  open import StemSeven.CircleExponents using (Exponent)
  open import TripleSphereExact using (shift)
  open import CofibrePowers using (Power; onto; along; based)
  import SuspendedClasses
  import SmashTwoSuspensions as Shift

  module At (A C : Pointed₀) (a : S₊ 7 → typ A)
      (ca : isConnectedFun 9 a) (cA : isConnected 8 (typ A))
      (cC : isConnected 14 (typ C)) (bottom : Power 12 2 (typ C)) where
    private
      J = join (typ A) (typ (Ω C))
      U = join (S₊ 7) (typ (Ω C))
      o : U
      o = inl (ptSn 7)
      f = join→ a (idfun (typ (Ω C)))
      e = shift 11 C

      sphere : (n : ℕ) → Iso (S₊∙ (suc (suc n)) ⋀ Ω C) (Susp (Susp (Susp^' n (typ (Ω C)))))
      sphere 0 = Shift.For.two (Ω C)
      sphere (suc n) = compIso (SuspSmashCommIso {A = S₊∙ (suc (suc n))} {B = Ω C})
        (congSuspIso (sphere n))

      abstract
        loop : isConnected 13 (typ (Ω C))
        loop = isConnectedPath 13 cC _ _

        low : Exponent 2 (π'Gr 11 (Ω C))
        low = onto (GroupIso→GroupHom (invGroupIso e)) 2 (bottom (pt C))
          (λ x → T.∣ Iso.fun (fst e) x , Iso.ret (fst e) x ∣₁)

        high : Exponent 2 (π'Gr 19 (SuspendedClasses.S 8 (Ω C)))
        high = up-exp 18 18 2 (18 , refl) {X = SuspendedClasses.S 7 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 7 loop) (up-exp 17 17 2 (17 , refl) {X = SuspendedClasses.S 6 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 6 loop) (up-exp 16 16 2 (16 , refl) {X = SuspendedClasses.S 5 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 5 loop) (up-exp 15 15 2 (15 , refl) {X = SuspendedClasses.S 4 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 4 loop) (up-exp 14 14 2 (14 , refl) {X = SuspendedClasses.S 3 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 3 loop) (up-exp 13 13 2 (13 , refl) {X = SuspendedClasses.S 2 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 2 loop) (up-exp 12 12 2 (12 , refl) {X = SuspendedClasses.S 1 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 1 loop) (up-exp 11 11 2 (11 , refl) {X = SuspendedClasses.S 0 (Ω C)}
          (SuspendedClasses.conn {Ω C} 13 0 loop) (low))))))))

        left : Power 19 2 U
        left = along 19 2 (compEquiv (invEquiv (isoToEquiv (SmashJoinIso {A = S₊∙ 7} {B = Ω C})))
          (congSuspEquiv (isoToEquiv (sphere 5))))
          (based 19 2 {X = SuspendedClasses.S 8 (Ω C)} (isConnectedSubtr 2 19
            (SuspendedClasses.conn {Ω C} 13 8 loop)) high)

        both : Power 19 2 J
        both = based 19 2 {X = J , f o} (isConnectedSubtr 2 19 (connected-join 8 13 cA loop))
          (onto (π'∘∙Hom 19 (f , refl)) 2 (left o)
            (post-surjective 19 (f , refl) (isConnectedFunSubtr 21 1 _ (joinConnected 9 13 ca loop))))

    abstract
      bound : Power 19 2 (Susp (A ⋀ Ω C))
      bound = along 19 2 (isoToEquiv (SmashJoinIso {A = A} {B = Ω C})) both

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DesuspendPowers using (down)
open import CofibrePowers using (Power; along; module Cut)
import RimQuotient

module At {A Z : Pointed₀} (f : A →∙ Z)
    (a : S₊ 7 → typ A) (ca : isConnectedFun 9 a)
    (cA : isConnected 8 (typ A)) (cf : isConnectedFun 13 (fst f)) where
  private
    module K = Cogap f
    module L = π'LES K.quotient
  module R = RimQuotient.For A (fst f)
  C = P.cofib∙ (fst f)
  module E = Cut 17 7 12 refl f cA cf

  private
    abstract
      cC : isConnected 14 (typ C)
      cC = isConnectedCofib 12 {f = fst f} cf

      cg : isConnectedFun 19 (fst K.cogap)
      cg = K.Connectivity.cogap-connected 7 12 cA cf

      gap : Power 12 2 (typ C) → Power 18 2 (P.cofib (fst K.cogap))
      gap bottom = down 1 18 18 2 (isConnectedCofib 18 {f = fst K.cogap} cg) (17 , refl)
        (along 19 2 R.quotient (RimGapJoin.At.bound A C a ca cA cC bottom))

    module W = Cut 18 7 13 refl K.cogap cA (isConnectedFunSubtr 14 5 _ cg)
    i = π'∘∙Hom 18 f
    j = π'∘∙Hom 18 K.cogap
    p = L.fib→A 18
    G = π'Gr 18 Z

    abstract
      square : (x : π' 19 A) → fst p (fst j x) ≡ fst i x
      square = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
        (sym (∘∙-assoc (fst , refl) K.cogap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd f)))))

  abstract
    eighteen : Power 17 16 (typ C) → (x : π' 18 Z) →
      isInIm (π'∘∙Hom 17 f) (pos 16 ℤ[ π'Gr 17 Z ]· x)
    eighteen = E.lift 16

    nineteen : Power 12 2 (typ C) → Power 18 64 (typ C) → (x : π' 19 Z) →
      isInIm (π'∘∙Hom 18 f) (pos 128 ℤ[ G ]· x)
    nineteen b e x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (w , l) → w , sym (square w) ∙ cong (fst p) l ∙ homPresℤ· p v (pos 2)
        ∙ cong (pos 2 ℤ[ G ]·_) t ∙ sym (multiply G x 2 64) }) (W.lift 2 (gap b) v) })
      (L.Ker-A→B⊂Im-fib→A 18 _ (homPresℤ· (L.A→B 18) x (pos 64) ∙ e (pt C) _))
