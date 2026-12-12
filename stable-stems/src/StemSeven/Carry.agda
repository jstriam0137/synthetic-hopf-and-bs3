{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Carry where

-- Normal form for an abelian extension D → G → ℤ/2 with a specified
-- odd element. The inverse and the addition on pairs are explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr; makeGroup-right)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (IsExact; ker∈im; im∈ker)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)

module On (G D : Group₀)
  (comm : (x y : fst G) → GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x)
  (l : GroupHom D G) (χ : GroupHom G (ℤGroup/ 2))
  (il : isInjective l) (exact : IsExact l χ)
  (x : fst G) (hit : fst χ x ≡ fone) where
  private
    module G = GroupStr (snd G)
    module D = GroupStr (snd D)
    module B = GroupStr (snd (ℤGroup/ 2))
    module U = AbGroupTheory (Group→AbGroup G comm)
    open IsGroupHom

    unique : (g : fst G) → isProp (fiber (fst l) g)
    unique g (d , p) (e , q) = Σ≡Prop (λ _ → G.is-set _ _) (isInjective→isMono l il (p ∙ sym q))

    recover : (g : fst G) → isInKer χ g → fiber (fst l) g
    recover g p = PT.rec (unique g) (λ h → h) (ker∈im (exact g) p)

    twice : fiber (fst l) (x G.· x)
    twice = recover _ (pres· (snd χ) x x ∙ cong₂ B._·_ hit hit)

  carry : fst D
  carry = fst twice

  read-carry : fst l carry ≡ pos 2 ℤ[ G ]· x
  read-carry = snd twice ∙ cong (x G.·_) (sym (G.·IdR x))

  Pair = Fin 2 × fst D
  zero : Pair
  zero = fzero , D.1g

  private
    rep : Fin 2 → fst G
    rep = ℤ/2-elim {A = λ _ → fst G} G.1g x
    rep-bit : (i : Fin 2) → fst χ (rep i) ≡ i
    rep-bit = ℤ/2-elim {A = λ i → fst χ (rep i) ≡ i} (pres1 (snd χ)) hit

  encode : Pair → fst G
  encode (i , d) = rep i G.· fst l d

  bit : (a : Pair) → fst χ (encode a) ≡ fst a
  bit (i , d) = pres· (snd χ) _ _
    ∙ cong₂ B._·_ (rep-bit i) (im∈ker (exact _) PT.∣ d , refl ∣₁) ∙ B.·IdR i

  private
    difference : (g : fst G) → fiber (fst l) (G.inv (rep (fst χ g)) G.· g)
    difference g = recover _ (pres· (snd χ) _ _
      ∙ cong (B._· fst χ g) (presinv (snd χ) _ ∙ cong B.inv (rep-bit (fst χ g)))
      ∙ B.·InvL (fst χ g))

  decode : fst G → Pair
  decode g = fst χ g , fst (difference g)

  private
    abstract
      sec : (g : fst G) → encode (decode g) ≡ g
      sec g = cong (rep (fst χ g) G.·_) (snd (difference g))
        ∙ G.·Assoc _ _ _ ∙ cong (G._· g) (G.·InvR _) ∙ G.·IdL _

      inj : (a b : Pair) → encode a ≡ encode b → a ≡ b
      inj (i , d) (j , e) p = cong₂ _,_ q (isInjective→isMono l il
        (GroupTheory.·CancelL G (rep i) (p ∙ cong (G._· fst l e) (cong rep (sym q)))))
        where
        q : i ≡ j
        q = sym (bit (i , d)) ∙ cong (fst χ) p ∙ bit (j , e)

  -- Only a pair of odd inputs contributes the extra term.
  private
    shift : Fin 2 → Fin 2 → fst D → fst D
    shift = ℤ/2-elim {A = λ _ → Fin 2 → fst D → fst D} (λ _ d → d)
      (ℤ/2-elim {A = λ _ → fst D → fst D} (λ d → d) (carry D.·_))

  add : Pair → Pair → Pair
  add (i , d) (j , e) = (i B.· j) , shift i j (d D.· e)

  negate : Pair → Pair
  negate (i , d) = i , ℤ/2-elim {A = λ _ → fst D} (D.inv d) (D.inv d D.· D.inv carry) i

  private
    merge : (i j : Fin 2) (t : fst D)
      → rep (i B.· j) G.· fst l (shift i j t) ≡ (rep i G.· rep j) G.· fst l t
    merge = ℤ/2-elim {A = λ i → (j : Fin 2) (t : fst D) →
      rep (i B.· j) G.· fst l (shift i j t) ≡ (rep i G.· rep j) G.· fst l t}
      (λ j t → cong (G._· fst l t) (cong rep (B.·IdL j) ∙ sym (G.·IdL _)))
      (ℤ/2-elim {A = λ j → (t : fst D) →
        rep (fone B.· j) G.· fst l (shift fone j t) ≡ (x G.· rep j) G.· fst l t}
        (λ t → cong (G._· fst l t) (sym (G.·IdR x)))
        (λ t → G.·IdL _ ∙ pres· (snd l) _ _ ∙ cong (G._· fst l t) (snd twice)))

    hom : (a b : Pair) → encode (add a b) ≡ encode a G.· encode b
    hom (i , d) (j , e) = merge i j (d D.· e)
      ∙ cong ((rep i G.· rep j) G.·_) (pres· (snd l) d e)
      ∙ U.comm-4 (rep i) (rep j) (fst l d) (fst l e)

    assoc : (a b c : Pair) → add a (add b c) ≡ add (add a b) c
    assoc a b c = inj _ _ (hom a (add b c) ∙ cong (encode a G.·_) (hom b c)
      ∙ G.·Assoc _ _ _ ∙ cong (G._· encode c) (sym (hom a b)) ∙ sym (hom (add a b) c))

    unit : (a : Pair) → add a zero ≡ a
    unit a = inj _ _ (hom a zero
      ∙ cong (encode a G.·_) (G.·IdL _ ∙ pres1 (snd l)) ∙ G.·IdR _)

    even : fst D → Pair
    even d = fzero , d

    inverse : (a : Pair) → add a (negate a) ≡ zero
    inverse (i , d) = ℤ/2-elim {A = λ j → add (j , d) (negate (j , d)) ≡ zero}
      (cong even (D.·InvR d))
      (cong even (cong (carry D.·_) (D.·Assoc _ _ _
        ∙ cong (D._· D.inv carry) (D.·InvR d) ∙ D.·IdL _) ∙ D.·InvR carry)) i

  Coordinates : Group₀
  Coordinates = makeGroup-right zero add negate (isSet× B.is-set D.is-set) assoc unit inverse

  equivalence : GroupEquiv Coordinates G
  equivalence = (encode , isoToIsEquiv (iso encode decode sec (λ a → inj _ a (sec (encode a)))))
    , makeIsGroupHom hom

  at-hopf : fst (fst equivalence) (fone , D.1g) ≡ x
  at-hopf = cong (x G.·_) (pres1 (snd l)) ∙ G.·IdR x

  at-even : (d : fst D) → fst (fst equivalence) (fzero , d) ≡ fst l d
  at-even d = G.·IdL (fst l d)

  odd-plus-odd : (d e : fst D) → add (fone , d) (fone , e) ≡ (fzero , carry D.· (d D.· e))
  odd-plus-odd d e = refl
