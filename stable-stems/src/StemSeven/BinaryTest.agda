{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BinaryTest where

-- The test on 4-torsion is sufficient on its own for the binary
-- upper bound. Since 45 kills the image of E, the
-- tripled quotient is injective on the kernel of multiplication by 32.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Stable using (K; bridge)
open import StemSeven.Projection using (G)
import StemSeven.TorsionBridge as B
import StemSeven.TorsionTransfer as TT

private
  times : ℕ → ℕ
  times 0 = 4
  times (suc n) = times n · 2

module Along (S G' K' : Group₀) (comm : TT.Comm G') (e : GroupEquiv G' K') where
  open B.Along G' K' comm e using (module High; module Stable; module At)

  module _ {Q : Group₀} (E : GroupHom S G') (project : GroupHom G' Q)
    (exact : (x : fst G') → isInKer project x → isInIm E x)
    (period : (x : fst S) → pos 46080 ℤ[ S ]· x ≡ GroupStr.1g (snd S))
    (kernel : (x : fst S) → isInKer E x → pos 2 ℤ[ S ]· x ≡ GroupStr.1g (snd S))
    (at-two : ImageBound 16 (pos 3 ℤ[ Q ]·_))
    (kill : (x : fst S) → pos 4 ℤ[ S ]· x ≡ GroupStr.1g (snd S) → isInKer E x) where

    private
      module U = GroupStr (snd S)
      module V = GroupStr (snd G')
      H = High.group 32
      incl : GroupHom H G'
      incl = fst , makeIsGroupHom (λ _ _ → refl)
      test = compGroupHom incl (compGroupHom (High.scale 3) project)

      grow : (n : ℕ) (x : fst S) → pos (times n) ℤ[ S ]· x ≡ U.1g → isInKer E x
      grow 0 = kill
      grow (suc n) x p = kill x (multiply S x 2 2 ∙ kernel (pos 2 ℤ[ S ]· x)
        (grow n _ (sym (multiply S x (times n) 2) ∙ p)))

    abstract
      image : (x : fst S) → pos 45 ℤ[ G' ]· fst E x ≡ V.1g
      image x = sym (homPresℤ· E x (pos 45))
        ∙ grow 8 _ (sym (multiply S x 1024 45) ∙ period x)

    private
      abstract
        mono : isInjective test
        mono (x , r) p = kerGroup≡ (High.scale 32)
          (sym (snd (TT.inverse 32 135 23 97 refl) G' x r)
            ∙ cong (pos 23 ℤ[ G' ]·_) (multiply G' x 45 3 ∙ T.rec (V.is-set _ _)
              (λ { (a , t) → cong (pos 45 ℤ[ G' ]·_) (sym t) ∙ image a }) (exact _ p))
            ∙ rUnitℤ· G' (pos 23))

    abstract
      high : Bound 16 (fst (High.group 32))
      high n f = T.map (λ { (label , eq) → label , λ i j p → isInjective→isMono test mono
        (homPresℤ· project (fst (f i)) (pos 3) ∙ eq i j p
          ∙ sym (homPresℤ· project (fst (f j)) (pos 3))) })
        (at-two n (λ i → fst project (fst (f i))))

      binary : Bound 16 (fst (Stable.group 32))
      binary = group-equiv-bound (At.equivalence 32) high

open Along (π'Gr 9 (S₊∙ 3)) G K (π'-comm 14 {A = S₊∙ 9}) bridge public using (image; high; binary)
