{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowerRims where

-- The vanishing/surjectivity problem in stems five and six is
-- controlled by the Whitehead attachment at three dimensions.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.JamesDescent using (module Tiny)
import StemSeven.JamesStage as J

private
  module Small {G H : Group₀} (p : GroupHom G H) (size : Bound 2 (fst G))
    (a : fst G) (nz : ¬ isInKer p a) where
    module U = GroupStr (snd G)
    abstract
      mono : isInjective p
      mono x zero = T.rec (U.is-set _ _) (λ { (l , f) →
        cases (l , f) (Tiny.repeated (l fzero) (l fone) (l flast)) }) (size 3 family)
        where
        family : Fin 3 → fst G
        family (0 , _) = U.1g
        family (1 , _) = x
        family (2 , _) = a
        family (suc (suc (suc n)) , k) = Empty.rec k
        open import Cubical.Data.Sum.Base using (_⊎_)
        open import StemThree.FiniteFamilyBound using (Labels)
        cases : ((l , f) : Labels 2 family) →
          ((l fzero ≡ l fone) ⊎ ((l fone ≡ l flast) ⊎ (l fzero ≡ l flast))) → x ≡ U.1g
        cases (l , f) (inl q) = sym (f fzero fone q)
        cases (l , f) (inr (inl q)) = Empty.rec (nz (cong (fst p) (sym (f fone flast q)) ∙ zero))
        cases (l , f) (inr (inr q)) = Empty.rec (nz (cong (fst p) (sym (f fzero flast q)) ∙ IsGroupHom.pres1 (snd p)))

module At (r n : ℕ) (rim-size : suc n + 1 ≤ J.At.t r)
  (stage-size : suc (suc n) + 1 ≤ 3 · J.At.d r) where
  open J.At r
  module W = InDegree (suc n)
  post = π'∘∙Hom n rim
  inc = Q.fib→A n
  column = compGroupHom post inc
  E = suspMapπ'Hom {A = X} (suc n)
  private
    abstract
      lower : isInjective column → isInjective inc
      lower mono x p = T.rec (ST.squash₂ _ _) (λ { (y , q) → sym q ∙ cong (fst post)
        (mono y (cong (fst inc) q ∙ p)) ∙ IsGroupHom.pres1 (snd post) })
        (post-surjective n rim (isConnectedFun≤ _ _ _ rim-size rim-connected) x)

      bottom-onto : isInjective column → isSurjective (Q.A→B (suc n))
      bottom-onto mono x = Q.Ker-B→fib⊂Im-A→B n x
        (lower mono _ (Q.Im-B→fib⊂Ker-fib→A n _ T.∣ x , refl ∣₁))

  abstract
    onto : isInjective column → isSurjective E
    onto mono y = T.rec T.squash₁
      (λ { (x , p) → T.map (λ { (z , q) → z ,
          sym (W.realize-bottom z) ∙ cong (fst W.realize) q ∙ p }) (bottom-onto mono x) })
      (W.onto stage-size y)

    detect : Bound 2 (π' (suc n) (S₊∙ s)) → (x : π' (suc n) (S₊∙ s)) →
      ¬ isInKer column x → isSurjective E
    detect b x nz = onto (Small.mono column b x nz)

module A = At 2 7 (1 , refl) (2 , refl)
module B = At 2 8 (0 , refl) (1 , refl)
module C = At 3 9 (2 , refl) (3 , refl)
module D = At 4 10 (4 , refl) (5 , refl)


