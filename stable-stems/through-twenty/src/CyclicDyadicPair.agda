{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicDyadicPair where

-- Specify a product of two cyclic 2-groups by two generators,
-- their orders and the distinctness of the terminal involutions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-comm)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInKer; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; isInjective→isMono; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import DyadicPowers using (module Op; dyadic; natural; size)
open import CyclicDyadic using (module Powers; module At)
open IsGroupHom

Independent : (V : Group₀) (r s : ℕ) (x y : fst V) → Type
Independent V r s x y = (dyadic V (suc r) x ≡ Op.1g V) × (dyadic V (suc s) y ≡ Op.1g V) ×
  (¬ (dyadic V r x ≡ Op.1g V)) × (¬ (dyadic V s y ≡ Op.1g V)) ×
  (¬ (dyadic V r x ≡ dyadic V s y))

private
  higher : (G : Group₀) (n k : ℕ) (x : fst G) → dyadic G k x ≡ Op.1g G →
    dyadic G (n + k) x ≡ Op.1g G
  higher G zero k x e = e
  higher G (suc n) k x e = cong (Op.twice G) (higher G n k x e) ∙ GroupStr.·IdR (snd G) _

module Pair (r s m n : ℕ) (a : size (suc r) ≡ 2 + m) (b : size (suc s) ≡ 2 + n) where
  module A = At r m a
  module B = At s n b
  C = DirProd A.C B.C
  private
    R = suc r
    S = suc s
    fst-hom : GroupHom C A.C
    fst-hom = fst , makeIsGroupHom (λ _ _ → refl)
    snd-hom : GroupHom C B.C
    snd-hom = snd , makeIsGroupHom (λ _ _ → refl)
    module U = Op A.C
    module V = Op B.C

  abstract
    period : (z : fst C) → dyadic C (R + S) z ≡ Op.1g C
    period z = ≡-× (natural fst-hom (R + S) z
      ∙ cong (λ j → dyadic A.C j (fst z)) (+-comm R S)
      ∙ higher A.C S R (fst z) (A.period (fst z)))
      (natural snd-hom (R + S) z ∙ higher B.C R S (snd z) (B.period (snd z)))

  module With (G : Group₀) (comm : Comm G) (x y : fst G) (proof : Independent G r s x y) where
    private
      module P = A.Into {G} x (fst proof)
      module Q = B.Into {G} y (fst (snd proof))
      module W = GroupStr (snd G)
      nz = snd (snd proof)
      p = fst P.f
      q = fst Q.f

    f : GroupHom C G
    fst f z = p (fst z) W.· q (snd z)
    snd f = makeIsGroupHom (λ z w →
      cong₂ W._·_ (pres· (snd P.f) (fst z) (fst w)) (pres· (snd Q.f) (snd z) (snd w))
      ∙ AbGroupTheory.comm-4 (Group→AbGroup G comm) _ _ _ _)

    abstract
      first : fst f (A.one , V.1g) ≡ x
      first = cong₂ W._·_ P.first (pres1 (snd Q.f)) ∙ W.·IdR _

      second : fst f (U.1g , B.one) ≡ y
      second = cong₂ W._·_ (pres1 (snd P.f)) Q.first ∙ W.·IdL _

    private
      rejects : isInKer f (A.middle , B.middle) → Empty.⊥
      rejects h = snd (snd nz) (GroupRight
        (sym (cong₂ W._·_ P.mark Q.mark) ∙ h))
        where
        u = dyadic G r x
        v = dyadic G s y
        GroupRight : u W.· v ≡ W.1g → u ≡ v
        GroupRight t = sym (W.·IdR u) ∙ cong (u W.·_) (sym (fst (snd proof)))
          ∙ W.·Assoc u v v ∙ cong (W._· v) t ∙ W.·IdL _

      on-two : (z : fst C) → isInKer f z → Op.twice C z ≡ Op.1g C → z ≡ Op.1g C
      on-two (i , j) h t = decide (A.classify i (cong fst t)) (B.classify j (cong snd t))
        where
        decide : (i ≡ U.1g) ⊎ (i ≡ A.middle) → (j ≡ V.1g) ⊎ (j ≡ B.middle) →
          (i , j) ≡ Op.1g C
        decide (inl u) (inl v) = ≡-× u v
        decide (inl u) (inr v) = Empty.rec (fst (snd nz)
          (sym (cong₂ W._·_ (cong p u ∙ pres1 (snd P.f)) (cong q v ∙ Q.mark) ∙ W.·IdL _) ∙ h))
        decide (inr u) (inl v) = Empty.rec (fst nz
          (sym (cong₂ W._·_ (cong p u ∙ P.mark) (cong q v ∙ pres1 (snd Q.f)) ∙ W.·IdR _) ∙ h))
        decide (inr u) (inr v) = Empty.rec (rejects (sym (cong (fst f) (≡-× u v)) ∙ h))

    abstract
      injective : isInjective f
      injective z h = Powers.reduce C f (R + S) z on-two h (period z)

      onto : Bound ((2 + m) · (2 + n)) (fst G) → isSurjective f
      onto bound w = T.map (λ { (v , t) → Iso.inv i v , t })
        (exhausts bound (λ v → fst f (Iso.inv i v))
          (λ {u} {v} e → sym (Iso.sec i u)
            ∙ cong (Iso.fun i) (isInjective→isMono f injective e) ∙ Iso.sec i v) w)
        where
        i : Iso (fst C) (Fin ((2 + m) · (2 + n)))
        i = Iso-Fin×Fin-Fin· {2 + m} {2 + n}

    chart : Bound ((2 + m) · (2 + n)) (fst G) → GroupEquiv C G
    chart h = BijectionIsoToGroupEquiv (bijIso f injective (onto h))
