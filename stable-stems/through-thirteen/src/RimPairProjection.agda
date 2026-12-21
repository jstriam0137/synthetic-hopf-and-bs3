{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairProjection where

-- For every lift of the second axis, only the Whitehead axis can
-- contribute odd torsion in degree 17. Its top coordinate detects it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import RimSphere using (module M)
open import RimSeventeen using (B; G; E₃; post; top; tail; compare; kernel)
open import AlphaBetaRise using (first; product; first-nonzero; first-three)
import RimTenComposite
import Cubical.Data.Empty
import JamesPair
import RimWedge as W
open IsGroupHom
module Pair = JamesPair.At M.rim M.rim-connected

module On (v : S₊∙ 10 →∙ M.Q.fib) where
  read = compGroupHom (π'∘∙Hom 16 (Pair.f v)) (M.Q.fib→A 16)
  private
    module X = GroupStr (snd G)
    p : S₊∙ 10 →∙ S₊∙ 4
    p = fst ∘ fst v , cong fst (snd v)
    scale = Torsion.scale G (π'-comm 15 {A = S₊∙ 4}) 8

    abstract
      left : (x : fst B) → fst read (fst W.i x) ≡ fst post x
      left = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ ((fst , refl) ∘∙ (M.rim ∘∙ u)) refl ∙ compare ST.∣ u ∣₂

      right : (x : π' 17 (S₊∙ 10)) → Period 8 G (fst read (fst W.j x))
      right x = cong (fst scale) (agrees x) ∙ RimTenComposite.composite p x
        where
        agrees : (a : π' 17 (S₊∙ 10)) → fst read (fst W.j a) ≡ fst (π'∘∙Hom 16 p) a
        agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ _ refl

      on-sum : (x : fst W.V) →
        fst scale (fst read (W.v x)) ≡ fst post (pos 8 ℤ[ B ]· fst W.forget x)
      on-sum x = pres· (snd (compGroupHom read scale)) _ _
        ∙ cong₂ X._·_ (cong (fst scale) (left (fst W.forget x))
          ∙ sym (homPresℤ· post _ (pos 8))) (right (fst W.other x)) ∙ X.·IdR _

  abstract
    projection : (x : fst W.V) →
      pos 16 ℤ[ G ]· fst read x ≡ fst post (pos 16 ℤ[ B ]· fst W.forget x)
    projection x = multiply G (fst read x) 8 2
      ∙ cong (fst scale) (sym (homPresℤ· read x (pos 2)) ∙ cong (fst read) (W.split x))
      ∙ homPresℤ· (compGroupHom read scale) (W.v x) (pos 2)
      ∙ cong (pos 2 ℤ[ G ]·_) (on-sum x)
      ∙ sym (homPresℤ· post _ (pos 2))
      ∙ cong (fst post) (sym (multiply B (fst W.forget x) 2 8))

    annihilate : (x : fst W.V) → isInKer top (fst read x) → Period 32 G (fst read x)
    annihilate x t = multiply G (fst read x) 2 16
      ∙ cong (pos 2 ℤ[ G ]·_) (projection x)
      ∙ send {n = 2} post _ (kernel _ (cong (fst top) (sym (projection x))
        ∙ homPresℤ· top _ (pos 16) ∙ cong (pos 16 ℤ[ B ]·_) t ∙ rUnitℤ· B (pos 16)))

    exclude : (x : fst W.V) → fst read x ≡ first → Cubical.Data.Empty.⊥
    exclude x t = first-nonzero (sym (snd (inverse 3 32 2 21 refl) G first first-three)
      ∙ cong (pos 2 ℤ[ G ]·_) (cong (pos 32 ℤ[ G ]·_) (sym t)
        ∙ annihilate x (cong (fst top) t ∙ cong fst (tail product)))
      ∙ rUnitℤ· G (pos 2))
