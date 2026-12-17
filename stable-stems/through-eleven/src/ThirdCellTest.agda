{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCellTest where

private
  module ThirdAlternatives where
    -- A nonzero three-class whose double is hit from C₂₄ is one of
    -- the two specified multiples of the image of the generator.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    import Cubical.Data.Empty as Empty
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom; isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (inverse)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StableStems.TwoValues using (module Cyclic)
    open import StemThree.CyclicPower using (module Generated)

    module At {V G : Group₀} (h : GroupHom V G) (e : GroupEquiv (ℤGroup/ 24) V)
      (z : fst V) (gen : fst (fst e) (1 , tt) ≡ z) where
      module M = GroupStr (snd G)
      module C = Cyclic 22 e z gen
      u = fst h z
      a = pos 8 ℤ[ G ]· u
      b = pos 16 ℤ[ G ]· u

      abstract
        period : pos 3 ℤ[ G ]· a ≡ M.1g
        period = sym (multiply G u 3 8) ∙ sym (homPresℤ· h z (pos 24))
          ∙ cong (fst h) (Chart.period 23 V e z) ∙ IsGroupHom.pres1 (snd h)

        twice : pos 2 ℤ[ G ]· a ≡ b
        twice = sym (multiply G u 2 8)

      private
        module F = Generated G a 2 period

        abstract
          hit : (x : fst G) → pos 3 ℤ[ G ]· x ≡ M.1g →
            isInIm h (pos 2 ℤ[ G ]· x) → isInIm F.hom x
          hit x p = T.map λ { (v , q) →
            let k = C.coefficient v
            in (pos k ℤ[ ℤGroup/ 3 ]· (1 , tt)) ,
              homPresℤ· F.hom (1 , tt) (pos k)
              ∙ cong (pos k ℤ[ G ]·_) (M.·IdR a)
              ∙ sym (multiply G u k 8)
              ∙ cong (λ j → pos j ℤ[ G ]· u) (Cubical.Data.Nat.·-comm k 8)
              ∙ multiply G u 8 k
              ∙ cong (pos 8 ℤ[ G ]·_) (sym (homPresℤ· h z (pos k))
                ∙ cong (fst h) (sym (C.expand v)) ∙ q)
              ∙ snd (inverse 3 2 8 5 refl) G x p }

      abstract
        alternatives : (x : fst G) → ¬ (x ≡ M.1g) → pos 3 ℤ[ G ]· x ≡ M.1g →
          isInIm h (pos 2 ℤ[ G ]· x) → T.∥ (x ≡ a) ⊎ (x ≡ b) ∥₁
        alternatives x nz p q = T.map (λ { (i , r) → choose i r }) (hit x p q)
          where
          choose : (i : Fin 3) → fst F.hom i ≡ x → (x ≡ a) ⊎ (x ≡ b)
          choose (0 , _) r = Empty.rec (nz (sym r))
          choose (1 , _) r = inl (sym r ∙ M.·IdR a)
          choose (2 , _) r = inr (sym r ∙ twice)

-- Compare the two signs of the spherical third-cell action with
-- the bottom product. The reduction also covers nonspherical lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π'; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; generator; third-stem-at-one)
import StemSeven.JamesReading as J
import StemSeven.JamesBoundary as B
open import MarkedThirdProduct using (mark; three; nonzero)
open import FourthTest using (x₄; x₅; Survives)
open import RimInjection using (enter; injective)
open import QuaternionicImage using (E₃)
open import MixedJames using (A; attach; written; doubled; read)

module Sign = ThirdAlternatives.At attach (third-stem 6) ∣ generator 6 ∣₂ (third-stem-at-one 6)
open Sign public using (a; b; twice; period)

x = written mark
Collision = T.∥ (x ≡ a) ⊎ (x ≡ b) ∥₁

private
  open IsGroupHom
  module M = GroupStr (snd A)
  module V = J.M.InDegree 13
  H = π'Gr 13 (Ω (S₊∙ 5))
  s = π'∘∙Hom 13 J.read-word

  abstract
    vanishes : isInKer s Sign.u
    vanishes = cong ∣_∣₂ (sym (∘∙-assoc J.read-word B.third-attaching (generator 6))
      ∙ cong (_∘∙ generator 6) B.read-third-null
      ∙ constantPointed≡ _ refl)

    killed : isInKer s x → x₅ ≡ 1π' 15
    killed e = sym (read x₄) ∙ cong (Iso.fun (fst V.adj)) e ∙ pres1 (snd V.adj)

abstract
  bottom-nonzero : ¬ (x ≡ 1π' 14)
  bottom-nonzero h = nonzero (injective mark three h)

  bottom-period : pos 3 ℤ[ A ]· x ≡ 1π' 14
  bottom-period = sym (homPresℤ· enter x₄ (pos 3))
    ∙ cong (fst enter) (sym (homPresℤ· E₃ mark (pos 3))
      ∙ cong (fst E₃) three ∙ pres1 (snd E₃)) ∙ pres1 (snd enter)

  necessary : x₅ ≡ 1π' 15 → Collision
  necessary e = Sign.alternatives x bottom-nonzero bottom-period (doubled mark e)

  sufficient : Collision → x₅ ≡ 1π' 15
  sufficient = T.rec (ST.squash₂ _ _) λ
    { (inl p) → killed (cong (fst s) p ∙ homPresℤ· s Sign.u (pos 8)
        ∙ cong (pos 8 ℤ[ H ]·_) vanishes ∙ rUnitℤ· H (pos 8))
    ; (inr p) → killed (cong (fst s) p ∙ homPresℤ· s Sign.u (pos 16)
        ∙ cong (pos 16 ℤ[ H ]·_) vanishes ∙ rUnitℤ· H (pos 16)) }

  criterion : (x₅ ≡ 1π' 15) ≡ Collision
  criterion = hPropExt (ST.squash₂ _ _) T.squash₁ necessary sufficient

  separate : ¬ (x ≡ a) → ¬ (x ≡ b) → Survives
  separate f g p = T.rec isProp⊥ (λ { (inl r) → f r ; (inr r) → g r }) (necessary p)

  null-action : a ≡ 1π' 14 → Survives
  null-action e = separate (λ p → bottom-nonzero (p ∙ e))
    (λ p → bottom-nonzero (p ∙ sym twice ∙ cong (pos 2 ℤ[ A ]·_) e ∙ rUnitℤ· A (pos 2)))
