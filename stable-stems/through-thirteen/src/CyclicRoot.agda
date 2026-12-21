{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicRoot where

-- If r divides n, every r-th root of a generator of order n has
-- order rn. Thus a single such root orients a merely cyclic group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; ·-assoc)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; zero-charac-gen; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (toℕ-injective; fone)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import ThreeByThree using (Period)
open import BinaryExponent using (times)

private
  abstract
    multiple : (l p : ℕ) → p mod suc l ≡ 0 → p ≡ (quotient p / suc l) · suc l
    multiple l p q = let n = suc l in sym (≡remainder+quotient n p)
      ∙ cong (_+ n · (quotient p / n)) q ∙ ·-comm n (quotient p / n)

module Root {G : Group₀} (c : Comm G) (r m k h : ℕ)
  (let n = suc (suc k)) (let N = suc (suc h))
  (divides : m · r ≡ n) (size : n · r ≡ N)
  (e : GroupEquiv (ℤGroup/ n) (Torsion.group G c n))
  (x : fst G) (root : pos r ℤ[ G ]· x ≡ fst (fst (fst e) fone)) where
  private
    module S = Torsion G c n
    module E = Chart (suc k) S.group e
    module A = GroupStr (snd G)
    include : GroupHom S.group G
    include = fst , makeIsGroupHom λ _ _ → refl

    opaque
      detect : (p : ℕ) → Period p G (pos r ℤ[ G ]· x) → p mod n ≡ 0
      detect p q = E.detect p (kerGroup≡ S.scale
        (homPresℤ· include E.generator (pos p)
          ∙ cong (pos p ℤ[ G ]·_) (sym root) ∙ q))

  opaque
    period : Period N G x
    period = cong (λ j → pos j ℤ[ G ]· x) (sym size) ∙ multiply G x n r
      ∙ cong (pos n ℤ[ G ]·_) root ∙ snd E.generator

    exact : (p : ℕ) → Period p G x → p mod N ≡ 0
    exact p q = cong (_mod N) factor ∙ zero-charac-gen N t
      where
      a : ℕ
      a = quotient p / n
      b : ℕ
      b = a · m
      t : ℕ
      t = quotient b / n

      eq : p ≡ b · r
      eq = multiple (suc k) p (detect p (times G r p x q))
        ∙ cong (a ·_) (sym divides) ∙ ·-assoc a m r

      eq' : b ≡ t · n
      eq' = multiple (suc k) b (detect b (sym (multiply G x b r)
        ∙ cong (λ j → pos j ℤ[ G ]· x) (sym eq) ∙ q))

      factor : p ≡ t · N
      factor = eq ∙ cong (_· r) eq' ∙ sym (·-assoc t n r) ∙ cong (t ·_) size

  private
    module P = Generated G x (suc h) period
    opaque
      injective : isInjective P.hom
      injective i q = toℕ-injective {k = N} (sym (<→mod≡id _ N
        (<ᵗ→< {n = fst i} {m = N} (snd i))) ∙ exact (fst i) q)

  module Complete (finite : T.∥ GroupEquiv (ℤGroup/ N) G ∥₁) where
    private
      opaque
        total : isEquiv P.map
        total = T.rec (isPropIsEquiv _) (λ u →
          finite-equivalence A.is-set (equivalence-bound (fst u) (fin-bound N))
            P.map (isInjective→isMono P.hom injective)) finite

    chart : GroupEquiv (ℤGroup/ N) G
    chart = (P.map , total) , snd P.hom

    mark : fst (fst chart) fone ≡ x
    mark = A.·IdR _
