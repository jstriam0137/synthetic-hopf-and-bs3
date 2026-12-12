{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleTop where

-- The residual image has exponent two. Consequently it suffices to
-- control triples in the target of the collapse of the second stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (pred-≤-pred; _≤_)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap; botᵣ)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (precompose-surjection)
open import StemSeven.TripleEight using (triple)
open import StemSeven.JamesTop using (module J₂; module Real; module Top; collapse; projection;
  image; FibreDescent; Reversal)
open J₂ using (stage; read)
open import StemSeven.JamesReversal using (reversal)
import StemSeven.JamesCyclicImage as Cyclic
import StemSeven.JamesResidual as R

Triples : π' 8 (S₊∙ 5) → Type₀
Triples x = (v : π' 8 (S₊∙ 5)) → PT.∥ Σ[ i ∈ Fin 8 ]
  pos 3 ℤ[ π'Gr 7 (S₊∙ 5) ]· v ≡ pos (fst i) ℤ[ π'Gr 7 (S₊∙ 5) ]· x ∥₁

private
  module W = GroupStr (snd R.C.Q)
  module T = GroupStr (snd (π'Gr 11 (S₊∙ 5)))
  open IsGroupHom

  module Flip (r : stage →∙ stage) (top : collapse ∘∙ r ≡ collapse)
    (letters : (u : fst stage) → fst read (fst r u) ≡ sym (fst read u)) where
    tr = π'∘∙Hom 10 r
    private
      adj : (S₊∙ 11 →∙ stage) → S₊∙ 12 →∙ S₊∙ 5
      adj f = botᵣ {A = S₊∙ 4} 11 (read ∘∙ f)

      inverse : (f : S₊∙ 11 →∙ stage) → adj (r ∘∙ f) ≡ -Π (adj f)
      inverse f k .fst north = north
      inverse f k .fst south = north
      inverse f k .fst (merid a i) = (letters (fst f a) ∙ cong sym (sym
        (cong-∙ (fst (adj f)) (merid a) (sym (merid (ptSn 11)))
          ∙ cong (fst read (fst f a) ∙_) (cong sym (snd (read ∘∙ f)))
          ∙ sym (rUnit _)))) k i
      inverse f k .snd = refl

    abstract
      plus : (x : π' 11 stage) → fst projection (fst tr x) ≡ fst projection x
      plus = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (sym (∘∙-assoc collapse r f) ∙ cong (_∘∙ f) top)

      minus : (x : π' 11 stage) → fst image (fst tr x) ≡ W.inv (fst image x)
      minus x = cong (fst R.residual) (step x) ∙ presinv (snd R.residual) _
        where
        step : (x : π' 11 stage) → fst Real.realize (fst tr x) ≡ T.inv (fst Real.realize x)
        step = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (inverse f)

  E₅ = suspMapπ'Hom {A = S₊∙ 5} 7
  E₆ = suspMapπ'Hom {A = S₊∙ 6} 8
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 9
  suspensions = compGroupHom E₅ (compGroupHom E₆ E₇)

  abstract
    onto : isSurjective suspensions
    onto = compSurjective E₅ (compGroupHom E₆ E₇)
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
        PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
          (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 7 4) f))
      (compSurjective E₆ E₇
        (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 8 5) f))
        (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 3} (isConnectedSuspMap 9 6) f)))

  G = π'Gr 10 (S₊∙ 8)
  three-top = compGroupHom projection (triple G (π'-comm 9 {A = S₊∙ 8}))

  module Apply (a : π' 8 (S₊∙ 5)) (cover : Triples a) (lower : FibreDescent) where
    abstract
      kernel : (x : π' 11 stage) → isInKer projection x → isInKer image x
      kernel x p = PT.rec (W.is-set _ _)
        (λ { (y , q) → cong (fst image) (sym q) ∙ lower y })
        (Top.Ker-A→B⊂Im-fib→A 10 x p)

    module A = Cyclic.Argument projection image kernel

    abstract
      square-from : Reversal → (x : π' 11 stage) → fst image x W.· fst image x ≡ W.1g
      square-from (r , top , letters) x = cong (fst image x W.·_)
        (A.transfer x (fst D.tr x) (sym (D.plus x)) ∙ D.minus x) ∙ W.·InvR _
        where module D = Flip r top letters

      square : (x : π' 11 stage) → fst image x W.· fst image x ≡ W.1g
      square x = PT.rec (W.is-set _ _) (λ rev → square-from rev x) reversal

      reduce : (x : π' 11 stage) → pos 3 ℤ[ R.C.Q ]· fst image x ≡ fst image x
      reduce x = cong (fst image x W.·_) (cong (fst image x W.·_) (W.·IdR (fst image x))
        ∙ square x) ∙ W.·IdR (fst image x)

      -- A class with zero tripled projection has trivial residual
      -- image, since tripling does not change that image.
      kernel-three : (x : π' 11 stage) → isInKer three-top x → isInKer image x
      kernel-three x p = sym (homPresℤ· image x (pos 3) ∙ reduce x)
        ∙ kernel (pos 3 ℤ[ π'Gr 10 stage ]· x) (homPresℤ· projection x (pos 3) ∙ p)

    module B = Cyclic.Argument three-top image kernel-three

    abstract
      powers : (x : π' 11 stage) → PT.∥ Σ[ m ∈ ℕ ] (m ≤ 7)
        × (fst three-top x ≡ pos m ℤ[ G ]· fst suspensions a) ∥₁
      powers x = PT.rec PT.squash₁ (λ { (v , p) → PT.map
        (λ { (i , eq) → fst i , pred-≤-pred (<ᵗ→< {fst i} {8} (snd i)) ,
          cong (pos 3 ℤ[ G ]·_) (sym p) ∙ sym (homPresℤ· suspensions v (pos 3))
          ∙ cong (fst suspensions) eq ∙ homPresℤ· suspensions a (pos (fst i)) })
        (cover v) }) (onto (fst projection x))

      gives : R.TwoCosets
      gives = precompose-surjection {m = 2} (fst R.residual) (fst Real.realize)
        (Real.onto (0 , refl)) (B.Given.bound square 7 (fst suspensions a) powers)

abstract
  two : (x : π' 8 (S₊∙ 5)) → Triples x → FibreDescent → R.TwoCosets
  two = Apply.gives
