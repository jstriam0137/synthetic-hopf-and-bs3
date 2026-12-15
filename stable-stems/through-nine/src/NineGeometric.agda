{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineGeometric where

-- A James–Hopf lift in π₁₂(S³). The halving theorem in dimension nine
-- suffices here, since the *previous* James map is already injective.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ⁻')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; GroupIso→GroupHom; GroupIso→GroupEquiv;
   invGroupIso; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (ten-two; twelve-five)
open import OddKernel using (A₂)
import StemSeven.RimRunJames as Pairs
import BoundaryHalves as B
import JamesTest
import EighthClassification as Eight
import SourceHalves
import SourceExponent

A = π'Gr 11 (S₊∙ 3)
U = π'Gr 11 (S₊∙ 5)

private
  open IsGroupHom
  module C = Chart 29 U twelve-five

adj : (m n : ℕ) → GroupIso (π'Gr (suc m) (S₊∙ (suc (suc n))))
  (π'Gr m (Ω (S₊∙ (suc (suc n)))))
fst (adj m n) = S.setTruncIso (invIso (botᵣIso {A = S₊∙ (suc n)} (suc m)))
snd (adj m n) = makeIsGroupHom (S.elim2 (λ _ _ → S.isSetPathImplicit)
  (λ f g → cong S.∣_∣₂ (hom-botᵣ⁻' {A = S₊∙ (suc n)} m f g)))

-- The unique element of order two in the marked cyclic group of order 30.
target : fst U
target = pos 15 ℤ[ U ]· C.generator

abstract
  nonzero : ¬ (target ≡ 1π' 12)
  nonzero e = snotz (C.detect 15 e)

  twice : pos 2 ℤ[ U ]· target ≡ 1π' 12
  twice = sym (multiply U C.generator 2 15) ∙ C.period C.generator

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  private
    module L = B.On h p
    open L using (D; V; d; module G)
    module F = L.L.C.F
    module M = GroupStr (snd D)
    halves = Eight.James.halves h p
    loop₃ = adj 10 1
    loop₅ = adj 10 3
    β = F.B→fib 9
    W = π'Gr 10 (Ω (S₊∙ 5))
    module C' = Chart 29 W (compGroupEquiv twelve-five (GroupIso→GroupEquiv loop₅))

  H : GroupHom A U
  H = compGroupHom (GroupIso→GroupHom loop₃)
    (compGroupHom (F.A→B 10) (GroupIso→GroupHom (invGroupIso loop₅)))

  private
    abstract
      -- Since π₁₁(S³) → π₁₁(S⁵) has zero kernel, π₁₀(F) is a
      -- quotient of π₁₂(S⁵), hence has exponent dividing 30.
      onto : (y : fst D) → isInIm β y
      onto y = F.Ker-fib→A⊂Im-B→fib 9 y
        (sym (Iso.sec (fst (adj 9 1)) (fst (F.fib→A 9) y))
          ∙ cong (Iso.fun (fst (adj 9 1))) (SourceHalves.On.vanish h p SourceExponent.exponent halves y)
          ∙ pres1 (snd (adj 9 1)))

      thirty : (y : fst D) → pos 30 ℤ[ D ]· y ≡ M.1g
      thirty y = T.rec (M.is-set _ _) (λ { (v , e) →
        cong (pos 30 ℤ[ D ]·_) (sym e) ∙ sym (homPresℤ· β v (pos 30))
          ∙ cong (fst β) (C'.period v) ∙ pres1 (snd β) }) (onto y)

      -- Modulo the image of π₁₀(S²) every class can be halved.
      -- Consequently every 15-fold multiple lies in that image.
      bottom : (y : fst D) → isInKer d (pos 15 ℤ[ D ]· y)
      bottom y = T.rec (GroupStr.is-set (snd V) _ _) (λ { (w , e) →
        homPresℤ· d y (pos 15) ∙ cong (pos 15 ℤ[ V ]·_) (sym e)
          ∙ sym (multiply V (fst d w) 15 2) ∙ sym (homPresℤ· d w (pos 30))
          ∙ cong (fst d) (thirty w) ∙ pres1 (snd d) }) (L.lift-half halves y)

      odd : (y : fst D) → isInKer d y → pos 15 ℤ[ D ]· y ≡ M.1g
      odd y r = T.rec (M.is-set _ _) (λ { (v , e) →
        cong (pos 15 ℤ[ D ]·_) (sym e) ∙ sym (homPresℤ· (G.A→B 9) v (pos 15))
          ∙ cong (fst (G.A→B 9)) (Chart.period 14 A₂ ten-two v) ∙ pres1 (snd (G.A→B 9)) })
        (G.Ker-B→fib⊂Im-A→B 8 y r)

  abstract
    -- Those multiples have period two as well, so they vanish.
    fifteen : (y : fst D) → pos 15 ℤ[ D ]· y ≡ M.1g
    fifteen y = sym (snd (inverse 15 2 8 1 refl) D _ (odd _ (bottom y)))
      ∙ cong (pos 8 ℤ[ D ]·_) (sym (multiply D y 2 15) ∙ thirty y)
      ∙ rUnitℤ· D (pos 8)

    lifts : (x : fst U) → isInIm H (pos 15 ℤ[ U ]· x)
    lifts x = T.map (λ { (v , e) → Iso.inv (fst loop₃) v ,
      cong (Iso.inv (fst loop₅)) (cong (fst (F.A→B 10)) (Iso.sec (fst loop₃) v) ∙ e)
        ∙ Iso.ret (fst loop₅) _ })
      (F.Ker-B→fib⊂Im-A→B 9 (Iso.fun (fst loop₅) (pos 15 ℤ[ U ]· x))
        (cong (fst β) (homPresℤ· (GroupIso→GroupHom loop₅) x (pos 15))
          ∙ homPresℤ· β _ (pos 15) ∙ fifteen _))

    realizes : isInIm H target
    realizes = lifts C.generator

    detects : (x : fst A) → fst H x ≡ target → ¬ (x ≡ 1π' 12)
    detects x e r = nonzero (sym e ∙ cong (fst H) r ∙ pres1 (snd H))

abstract
  nontrivial : T.∥ Σ[ x ∈ fst A ] ¬ (x ≡ 1π' 12) ∥₁
  nontrivial = T.rec T.squash₁ (λ { (h , p) →
    T.map (λ { (x , e) → x , On.detects h p x e }) (On.realizes h p) }) Pairs.extension
