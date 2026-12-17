{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreProjection where

-- The low-degree tests for M = C₃(13).
-- The top projection has order dividing three after precomposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (·Comm; ·suc→0)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; merid; suspFun∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupIso)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspendedClasses using (pointed; step)
open import StableStems.ClassicalLow using (first)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import MooreThirteen using (d; M; inc; q; killed; module Top)
open ST using (∣_∣₂)
open IsGroupHom

private
  δ : S₊∙ 14 →∙ S₊∙ 14
  δ = suspFun∙ (fst d)

  null : (x : typ M) → fst δ (fst q x) ≡ north
  null (P.inl _) = refl
  null (P.inr x) = sym (merid x)
  null (P.push x i) j = merid (fst d x) (i ∧ ~ j)

  W : (k : ℕ) → Group₀
  W k = π'Gr (suc k) (S₊∙ 14)
  module U (k : ℕ) (range : 2 + k ≤ 25) where
    E = step (S₊∙ 13) 12 k (sphereConnected 13) range
    H = π'∘∙Hom (suc k) (degree 13 3)

    abstract
      times : (x : fst (W k)) → fst H x ≡ pos 3 ℤ[ W k ]· x
      times x = cong (fst H) (sym (secEq (fst E) x)) ∙ formula (invEq (fst E) x)
        ∙ cong (pos 3 ℤ[ W k ]·_) (secEq (fst E) x)
        where
        formula : (y : fst (π'Gr k (S₊∙ 13))) → fst H (fst (fst E) y) ≡ pos 3 ℤ[ W k ]· fst (fst E) y
        formula = ST.elim (λ _ → ST.isSetPathImplicit) λ u → target-degree {m = k} {n = 12} u 3

      zero : (x : fst (π'Gr (suc k) M)) → pos 3 ℤ[ W k ]· fst (π'∘∙Hom (suc k) q) x ≡ 1π' (suc (suc k))
      zero = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        sym (times ∣ q ∘∙ f ∣₂) ∙ cong (ST.map (_∘∙ (q ∘∙ f))) (sym (ordinary-degree-class 12 3))
        ∙ pointed (isConnectedSubtr 3 12 (sphereConnected 14))
          (δ ∘∙ (q ∘∙ f)) (const∙ (S₊∙ (suc (suc k))) (S₊∙ 14)) (funExt (null ∘ fst f))

  module Integer (D : Group₀) (e : GroupIso D ℤGroup) where
    z = GroupIso→GroupHom e
    abstract
      cancel : (n : ℕ) (x : fst D) → pos (suc n) ℤ[ D ]· x ≡ GroupStr.1g (snd D) →
        x ≡ GroupStr.1g (snd D)
      cancel n x p = sym (Iso.ret (fst e) x) ∙ cong (Iso.inv (fst e))
        (·suc→0 (fst z x) n (·Comm _ _ ∙ ℤ·≡· (pos (suc n)) _
          ∙ sym (homPresℤ· z x (pos (suc n))) ∙ cong (fst z) p ∙ pres1 (snd z))
          ∙ sym (pres1 (snd z))) ∙ Iso.ret (fst e) _

  A = π'Gr 13 (S₊∙ 13)
  B = π'Gr 13 M
  i = π'∘∙Hom 13 inc
  a = step (S₊∙ 12) 11 12 (sphereConnected 12) (9 , refl)

  abstract
    bottom : (x : fst A) → fst i x ≡ 1π' 14
    bottom x = sym (GroupStr.·IdR (snd B) (fst i x))
      ∙ cong (GroupStr._·_ (snd B) (fst i x)) (sym (sym (homPresℤ· i x (pos 2)) ∙ cong (fst i)
        (Chart.period 1 A (first 10) x) ∙ pres1 (snd i)))
      ∙ sym (homPresℤ· i x (pos 3)) ∙ cong (fst i)
        (cong (pos 3 ℤ[ A ]·_) (sym (secEq (fst a) x)))
      ∙ hit (invEq (fst a) x)
      where

      hit : (y : fst (π'Gr 12 (S₊∙ 12))) → fst i (pos 3 ℤ[ A ]· fst (fst a) y) ≡ 1π' 14
      hit = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong (fst i) (sym (target-degree {m = 12} {n = 11} f 3))
        ∙ cong ∣_∣₂ (sym (∘∙-assoc inc d (suspMap 12 f)))
        ∙ cong (ST.map (_∘∙ suspMap 12 f)) killed
        ∙ pointed (isConnectedSubtr 3 11 MooreThirteen.connected) (const∙ (S₊∙ 13) M ∘∙ suspMap 12 f) (const∙ (S₊∙ 14) M) refl

abstract
  fourteen : (x : fst B) → x ≡ 1π' 14
  fourteen x = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ bottom v })
    (Top.kernel 13 2 11 refl refl x (Integer.cancel (W 12) (πₙ'Sⁿ≅ℤ 13) 2 _ (U.zero 12 (11 , refl) x)))

  three : (x : fst (π'Gr 16 M)) → pos 3 ℤ[ π'Gr 16 M ]· x ≡ 1π' 17
  three x = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ cong (fst (π'∘∙Hom 16 inc))
    (isContr→isProp (fourth-stem 7) v (1π' 17)) ∙ pres1 (snd (π'∘∙Hom 16 inc)) })
    (Top.kernel 16 5 8 refl refl _ (homPresℤ· (π'∘∙Hom 16 q) x (pos 3) ∙ U.zero 15 (8 , refl) x))
