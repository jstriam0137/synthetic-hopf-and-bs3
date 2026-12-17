{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAxis where

private
  module RimMoore where
    -- A self-map of nonzero degree on S¹⁴ contributes at most the
    -- first stable stem to π₁₅ of its cofiber.
    open import Cubical.Foundations.Prelude
    import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Int using (pos; isIntegralℤ)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Sn.Degree using (degree; degreeConst; degreeComp; degree∥₂Iso)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    open import StemSeven.CircleExponents using (Exponent; four)
    open import StableStems.Range using (module Stem)
    open import SuspendedClasses using (pointed)
    import StemSeven.MooreCone as Cone

    private
      open IsGroupHom
      A = S₊∙ 14
      e = Stem.stabilize 1 11
      i = GroupEquiv→GroupHom e

      abstract
        two : Exponent 2 (π'Gr 14 A)
        two x = cong (pos 2 ℤ[ π'Gr 14 A ]·_) (sym (secEq (fst e) x))
          ∙ sym (homPresℤ· i (invEq (fst e) x) (pos 2))
          ∙ cong (fst i) (four _) ∙ pres1 (snd i)

    module For (f : S₊ 14 → S₊ 14) (at : f (ptSn 14) ≡ ptSn 14)
      (d : ¬ (degree 14 f ≡ pos 0)) where
      open Cone.On 13 f
      private
        r = π'∘∙Hom {A = A} {B = A} 13 (f , at)
        c = Q.fib→A 13
        a = π'∘∙Hom 13 rim
        b = Q.A→B 14

        adjust : X ≃∙ A
        adjust = Cubical.Foundations.Equiv.idEquiv _ , at

        abstract
          mono : isInjective r
          mono = ST.elim (λ _ → isProp→isSet
            (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _)) λ g h →
            T.rec (ST.squash₂ _ _) (pointed (isConnectedSubtr 3 12 (sphereConnected 14))
              g (const∙ A A)) (Iso.fun ST.PathIdTrunc₀Iso
                (isoFunInjective (degree∥₂Iso 13) ∣ fst g ∣₂ ∣ (λ _ → ptSn 14) ∣₂
                  (isIntegralℤ (degree 14 f) (degree 14 (fst g))
                    (sym (degreeComp 14 f (fst g))
                    ∙ cong (Iso.fun (degree∥₂Iso 13)) (cong (ST.map fst) h)
                    ∙ degreeConst 14) d ∙ sym (degreeConst 14))))

          square : (x : π' 14 A) → fst r x ≡ fst (fst (π'Iso 13 adjust)) (fst c (fst a x))
          square = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
            (cong (_∘∙ u) (ΣPathP (refl , Cubical.Foundations.GroupoidLaws.lUnit at
              ∙ cong (_∙ at) (rUnit refl)))
              ∙ ∘∙-assoc (≃∙map adjust) ((fst , refl) ∘∙ rim) u
              ∙ cong (≃∙map adjust ∘∙_) (∘∙-assoc (fst , refl) rim u))

          onto : isSurjective b
          onto x = Q.Ker-B→fib⊂Im-A→B 13 x
            (T.rec (ST.squash₂ _ _) (λ { (u , p) →
              sym p ∙ cong (fst a) (mono u (square u ∙ cong (fst (fst (π'Iso 13 adjust)))
                (cong (fst c) p ∙ Q.Im-B→fib⊂Ker-fib→A 13 _ T.∣ x , refl ∣₁)
                ∙ pres1 (snd (π'Iso 13 adjust)))) ∙ pres1 (snd a) })
              (post-surjective 13 rim (isConnectedFunSubtr 15 12 _ connected) (fst (Q.B→fib 13) x)))

      abstract
        bound : Exponent 2 (π'Gr 14 Y)
        bound x = T.rec (ST.squash₂ _ _) (λ { (v , p) →
          cong (pos 2 ℤ[ π'Gr 14 Y ]·_) (sym p) ∙ sym (homPresℤ· b v (pos 2))
            ∙ cong (fst b) (small v) ∙ pres1 (snd b) }) (onto x)
          where
          j : Cubical.Algebra.Group.Morphisms.GroupEquiv (π'Gr 14 X) (π'Gr 14 A)
          j = π'Iso 14 adjust
          small : Exponent 2 (π'Gr 14 X)
          small v = isoFunInjective (Cubical.Foundations.Equiv.equivToIso (fst j)) _ _
            (homPresℤ· (GroupEquiv→GroupHom j) v (pos 2) ∙ two _ ∙ sym (pres1 (snd j)))

-- Collapse the suspended S³ axis. The remaining piece is a Moore
-- space. Its π₁₅ has exponent two and the collapsed axis contributes
-- the zero fourth stable stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; ⋁↪; cofibInl-⋁)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; north)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.NineRunExcision using (up; quotient; c-up; cf-up; move-exp)
open import StemSeven.PairCollapse using (exchange)
open import StemSeven.CircleExponents using (Exponent)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SuspendedClasses using (step)
import FibreConeExcision as Excision
import RimSphere as R

private
  open IsGroupHom
  B = S₊∙ 3 ⋁∙ₗ S₊∙ 6
  pr : typ B → S₊ 6
  pr = snd ∘ ⋁↪ {A = S₊∙ 3} {B = S₊∙ 6}
  j : S₊ 3 → typ B
  j = P.inl
  Y = Susp∙ (Susp^' 7 (typ R.W))

  abstract
    degree-up : (g : S₊ 6 → S₊ 6) → degree 6 g ≡ degree 14 (up 8 g)
    degree-up g = degreeSusp 6 g ∙ degreeSusp 7 (up 1 g) ∙ degreeSusp 8 (up 2 g)
      ∙ degreeSusp 9 (up 3 g) ∙ degreeSusp 10 (up 4 g) ∙ degreeSusp 11 (up 5 g)
      ∙ degreeSusp 12 (up 6 g) ∙ degreeSusp 13 (up 7 g)

module Model (σ : S₊ 6 → typ B) (d : ¬ (degree 6 (pr ∘ σ) ≡ pos 0))
    (map : P.cofib σ → typ R.W) (onto : isConnectedFun 8 map)
    (loops : isConnected 4 (typ R.W)) where
  private
    X = Susp∙ (Susp^' 7 (P.cofib σ))
    a : S₊ 3 → P.cofib σ
    a x = P.inr (j x)
    i : S₊∙ 11 →∙ X
    i = up 8 a , refl
    g = up 8 (pr ∘ σ)
    F = P.cofib∙ g

    abstract
      projection : (b : typ B) → Iso.fun (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6}) (P.inr b) ≡ pr b
      projection (P.inl _) = refl
      projection (P.inr _) = refl
      projection (P.push tt i) = refl

      base : P.cofib a ≃ P.cofib (pr ∘ σ)
      base = compEquiv (exchange σ j)
        (P.pushoutEquiv _ _ (λ _ → tt) (pr ∘ σ) (idEquiv _) (idEquiv _)
          (isoToEquiv (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6})) refl (funExt (projection ∘ σ)))

      enough : isConnectedFun 6 (fst i)
      enough = isConnectedFunCancel' (fst i) (λ _ → tt) 6
        (isConnected→isConnectedFun 7 (isConnectedSubtr 7 5 (c-up 8 4
          (connectedFunPresConnected 4 {f = map} loops (isConnectedFunSubtr 4 4 map onto)))))
        (isConnected→isConnectedFun 6 (isConnectedSubtr 6 6 (sphereConnected 11)))

      target-connected : isConnected 2 (typ F)
      target-connected = isConnectedCofib 0 {f = g}
        (isConnectedFunCancel' g (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 13 (sphereConnected 14)))
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 14 (sphereConnected 14))))

    module E = Excision.Attachment 14 11 5 refl (sphereConnected 11) i enough

    abstract
      target : Exponent 2 (π'Gr 14 E.Y)
      target = move-exp 14 2
        (compEquiv (quotient 8 a base) (invEquiv (quotient 8 (pr ∘ σ) (idEquiv _))))
        target-connected (pt F)
        (RimMoore.For.bound g refl (λ p → d (degree-up (pr ∘ σ) ∙ p))) (pt E.Y)

      source : Exponent 2 (π'Gr 14 X)
      source x = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
         ∙ cong (fst h) (isContr→isProp (fourth-stem 5) v _) ∙ pres1 (snd h) })
        (E.kernel _ (homPresℤ· (π'∘∙Hom 14 E.j) x (pos 2) ∙ target _))
        where
        h : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 14 (S₊∙ 11)) (π'Gr 14 X)
        h = π'∘∙Hom 14 i

    f : X →∙ Y
    f = up 8 map , refl
    r = π'∘∙Hom 14 f
    e = step R.Q 9 13 R.connected (4 , refl)
    h = GroupEquiv→GroupHom e

    abstract
      cover : Exponent 2 (π'Gr 14 Y)
      cover x = T.rec (ST.squash₂ _ _) (λ { (u , t) →
        cong (pos 2 ℤ[ π'Gr 14 Y ]·_) (sym t)
        ∙ sym (homPresℤ· r u (pos 2)) ∙ cong (fst r) (source u) ∙ pres1 (snd r) })
        (post-surjective 14 f (cf-up 8 8 map onto) x)

      one : Exponent 2 (π'Gr 14 (Susp∙ (typ R.Q)))
      one = move-exp 14 2 R.quotient (isConnectedSubtr 2 10 (c-up 8 4 loops)) north cover north

  abstract
    bound : Exponent 2 (π'Gr 13 R.Q)
    bound x = sym (retEq (fst e) _)
      ∙ cong (invEq (fst e)) (homPresℤ· h x (pos 2) ∙ one _ ∙ sym (pres1 (snd h)))
      ∙ retEq (fst e) _
