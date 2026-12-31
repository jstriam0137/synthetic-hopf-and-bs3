{-# OPTIONS --safe --cubical --guardedness #-}
module CyclicCosetComplement where

-- A cyclic subgroup of index two and an exterior class b of
-- order dividing four determine a product whenever the subgroup
-- has order 2ʳ with r ≥ 2. A half of 2b supplies the correction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Sum as Sum
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; isInjective→isMono)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import DyadicPowers using (module Op; dyadic; natural; size; module At)
open import CyclicDyadic using (module Powers)
open import CyclicDyadicPair using (Independent; module Pair)
import CosetFamilies as Fam
open IsGroupHom

module Along (r m : ℕ) (e : size (suc (suc r)) ≡ 2 + m) where
  module M = Pair (suc r) 0 m 0 e refl
  module A = M.A
  module U = GroupStr (snd A.C)
  Mark : (G : Group₀) (x b : fst G) → Type
  Mark G x b = Σ[ a ∈ GroupEquiv M.C G ]
    (fst (fst a) (A.one , Op.1g M.B.C) ≡ x) ×
    (Σ[ j ∈ fst A.C ] fst (fst a) (j , M.B.one) ≡ b)

  module Given {G : Group₀} (c : Comm G) (small : Bound ((2 + m) · 2) (fst G))
    (x b : fst G) (period : dyadic G (suc (suc r)) x ≡ Op.1g G)
    (live : ¬ (dyadic G (suc r) x ≡ Op.1g G)) (four : dyadic G 2 b ≡ Op.1g G)
    (outside : (j : fst A.C) → ¬ (b ≡ fst (A.Into.f {G = G} x period) j)) where
    module L = A.Into {G = G} x period
    module V = GroupStr (snd G)
    private
      module P = At (Group→AbGroup G c)
      f = L.f
      abstract
        faithful : isInjective f
        faithful y h = Powers.reduce A.C f (suc (suc r)) y on-two h (A.period y)
          where
          on-two : (z : fst A.C) → isInKer f z → Op.twice A.C z ≡ U.1g → z ≡ U.1g
          on-two z k t = Sum.rec (λ p → p)
            (λ p → Empty.rec (live (sym L.mark ∙ cong (fst f) (sym p) ∙ k))) (A.classify z t)

        twice-in : isInIm f (Op.twice G b)
        twice-in = Fam.Extend.twice-in idGroupHom f b outside (2 + m)
          ((λ i → i) , isInjective→isMono f faithful)
          (subst (λ n → Bound n (fst G)) (·-comm (2 + m) 2) small)

        adjust : (j : fst A.C) → fst f j ≡ Op.twice G b →
          Σ[ i ∈ fst A.C ] fst f (Op.twice A.C i) ≡ Op.twice G b
        adjust j h = Sum.rec (λ p → U.1g , cong (fst f) (U.·IdR _ ∙ sym p) ∙ h)
          (λ p → dyadic A.C r A.one , cong (fst f) (sym p) ∙ h)
          (A.classify j (faithful _ (pres· (snd f) j j ∙ cong (Op.twice G) h ∙ four)))

      module With (i : fst A.C) (h : fst f (Op.twice A.C i) ≡ Op.twice G b) where
        y = V.inv (fst f i) V.· b
        abstract
          restore : fst f i V.· y ≡ b
          restore = V.·Assoc _ _ _ ∙ cong (V._· b) (V.·InvR _) ∙ V.·IdL _

          apart : (j : fst A.C) → ¬ (y ≡ fst f j)
          apart j t = outside (i U.· j) (sym restore ∙ cong (fst f i V.·_) t ∙ sym (pres· (snd f) i j))

          square : Op.twice G y ≡ V.1g
          square = pres· (snd (P.mul 1)) (V.inv (fst f i)) b
            ∙ cong₂ V._·_ (presinv (snd (P.mul 1)) (fst f i)
              ∙ cong V.inv (sym (pres· (snd f) i i) ∙ h)) refl ∙ V.·InvL _

          independent : Independent G (suc r) 0 x y
          independent = period , square , live ,
            (λ t → apart U.1g (t ∙ sym (pres1 (snd f)))) ,
            (λ t → apart A.middle (sym t ∙ sym L.mark))

        module D = M.With G c x y independent
        abstract
          value : fst D.f (i , M.B.one) ≡ b
          value = cong (fst f i V.·_) (M.B.Into.first {G} y square) ∙ restore

        marked : Mark G x b
        marked = D.chart small , D.first , i , value

    abstract
      result : T.∥ Mark G x b ∥₁
      result = T.map (λ { (j , h) → let k = adjust j h in With.marked (fst k) (snd k) }) twice-in
