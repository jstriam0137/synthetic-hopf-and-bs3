{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthJamesCount where

-- The 2-primary order of π₁₇(S⁴) is 32. A nonzero James value
-- in π₁₈(S⁵) supplies a second coset of the suspension image.
-- The resulting 64 labels saturate the bound 4 · 16.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.BoundTransfers using (fin-bound)

private module ExactPairSaturation where
  -- An exactness argument with no decidable equality on the middle group.
  -- Over each fixed label the differences land in the image of d.
  -- If the joint family attains the product bound, d must be injective.
  open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
  open import Cubical.Data.Fin.Base using (Fin; fzero; any?)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Relation.Nullary using (yes; no)
  open import StemThree.FiniteFamilyBound using (Bound; finite-choice; pair-label; pair-label-injective)
  open import StemThree.BoundExhaustion using (exhausts)
  open import StemThree.FiniteFamilyBound using (Labels)

  product : {m n : ℕ} {X Y : Type₀} → Bound m X → Bound n Y → Bound (m · n) (X × Y)
  product {m} {n} a b l f = T.rec T.squash₁
    (λ x → T.map (join x) (b l (λ i → snd (f i)))) (a l (λ i → fst (f i)))
    where
    join : Labels m (λ i → fst (f i)) → Labels n (λ i → snd (f i)) → Labels (m · n) f
    join (u , p) (v , q) = (λ i → pair-label (u i , v i)) , λ i j h →
      let both = pair-label-injective {a = u i , v i} {b = u j , v j} h
      in ≡-× (p i j (cong fst both)) (q i j (cong snd both))

  module At {m n : ℕ} {V : Type₀} {W : Group₀} (small : Bound n V)
    (d : V → fst W) (label : Fin (suc m · n) → Fin (suc m)) (x : Fin (suc m · n) → fst W)
    (joint : (i j : Fin (suc m · n)) → label i ≡ label j → x i ≡ x j → i ≡ j)
    (exact : (i j : Fin (suc m · n)) → label i ≡ label j →
      T.∥ Σ[ v ∈ V ] d v ≡ GroupStr._·_ (snd W) (x i) (GroupStr.inv (snd W) (x j)) ∥₁) where
    private
      module A = GroupStr (snd W)
      I₀ = Fin (suc m · n)
      -- Only occupied labels need representatives.
      ref : Fin (suc m) → I₀ → I₀
      ref a i with any? (λ j → discreteFin (label j) a)
      ... | yes (j , _) = j
      ... | no _ = i

      index : I₀ → I₀
      index i = ref (label i) i

      same : (i : I₀) → label i ≡ label (index i)
      same i with any? (λ j → discreteFin (label j) (label i))
      ... | yes (_ , p) = sym p
      ... | no _ = refl

      fixed : (a : Fin (suc m)) (i j : I₀) → label i ≡ a → ref a i ≡ ref a j
      fixed a i j p with any? (λ k → discreteFin (label k) a)
      ... | yes _ = refl
      ... | no f = Empty.rec (f (i , p))

      agree : (i j : I₀) → label i ≡ label j → index i ≡ index j
      agree i j p = fixed (label i) i j refl ∙ cong (λ z → ref z j) p

      module Chosen (s : (i : I₀) → Σ[ v ∈ V ] d v ≡ x i A.· A.inv (x (index i))) where
        code : I₀ → Fin (suc m) × V
        code i = label i , fst (s i)
        view : Fin (suc m) × V → Fin (suc m) × fst W
        view (l , v) = l , d v
        abstract
          detect : (i j : I₀) → view (code i) ≡ view (code j) → i ≡ j
          detect i j p = joint i j (cong fst p)
            (GroupTheory.·CancelR W (A.inv (x (index i)))
              (sym (snd (s i)) ∙ cong snd p ∙ snd (s j)
                ∙ cong (λ k → x j A.· A.inv (x k)) (sym (agree i j (cong fst p)))))

          cover : (u : Fin (suc m) × V) → T.∥ Σ[ i ∈ I₀ ] code i ≡ u ∥₁
          cover = exhausts (product (fin-bound (suc m)) small) code
            (λ {i} {j} p → detect i j (cong view p))

          cancel : (a b : V) → d a ≡ d b → T.∥ a ≡ b ∥₁
          cancel a b p = T.map2 (λ { (i , q) (j , r) → cong snd (sym q
            ∙ cong code (detect i j (cong view q ∙ ≡-× refl p ∙ sym (cong view r))) ∙ r) })
            (cover (fzero , a)) (cover (fzero , b))

    abstract
      injective : isSet V → (a b : V) → d a ≡ d b → a ≡ b
      injective set a b p = T.rec (set _ _) (λ s → T.rec (set _ _) (λ q → q)
        (Chosen.cancel s a b p)) (finite-choice (λ i → exact i (index i) (same i)))

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; invIso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv; idGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; inverse)
open import StemThree.FiniteFamilyBound using (pair-label; pair-label-injective)
open import StemThree.TwoPrimaryReadout using (multiply)
open ExactPairSaturation using (product)

open IsGroupHom

C = ℤGroup/_
infixr 6 _⊕_
_⊕_ = DirProd
Four = (C 8 ⊕ C 2 ⊕ C 3) ⊕ C 2 ⊕ C 3
Five = (C 3 ⊕ C 2) ⊕ C 2
Nine = C 8 ⊕ C 2 ⊕ C 3
private
  split-power : (A B : Group₀) (n : ℕ) (u : fst A) (v : fst B)
    → pos n ℤ[ A ]· u ≡ GroupStr.1g (snd A) → pos n ℤ[ B ]· v ≡ GroupStr.1g (snd B)
    → pos n ℤ[ A ⊕ B ]· (u , v) ≡ GroupStr.1g (snd (A ⊕ B))
  split-power A B n u v p q =
    let f : GroupHom (A ⊕ B) A
        f = fst , makeIsGroupHom (λ _ _ → refl)
        g : GroupHom (A ⊕ B) B
        g = snd , makeIsGroupHom (λ _ _ → refl)
    in ≡-× (homPresℤ· f (u , v) (pos n) ∙ p) (homPresℤ· g (u , v) (pos n) ∙ q)
  module A₈ = Chart 7 (C 8) idGroupEquiv
  module A₃ = Chart 2 (C 3) idGroupEquiv
  module A₂ = Chart 1 (C 2) idGroupEquiv
  abstract
    eight : (x : Fin 2) → pos 8 ℤ[ C 2 ]· x ≡ (0 , tt)
    eight x = multiply (C 2) x 4 2 ∙ cong (pos 4 ℤ[ C 2 ]·_) (A₂.period x) ∙ rUnitℤ· (C 2) (pos 4)
    third : (x : Fin 3) → pos 24 ℤ[ C 3 ]· x ≡ (0 , tt)
    third x = multiply (C 3) x 8 3 ∙ cong (pos 8 ℤ[ C 3 ]·_) (A₃.period x) ∙ rUnitℤ· (C 3) (pos 8)

module On {A : Group₀} (a : GroupEquiv Four A) where
  private
    module X = GroupStr (snd A)
    e = GroupEquiv→GroupHom a
    abstract
      repeat : {B : Group₀} (x : fst B) → pos 8 ℤ[ B ]· x ≡ GroupStr.1g (snd B) →
        pos 24 ℤ[ B ]· x ≡ GroupStr.1g (snd B)
      repeat {B} x p = multiply B x 3 8 ∙ cong (pos 3 ℤ[ B ]·_) p ∙ rUnitℤ· B (pos 3)
      period : (x : fst Four) → pos 24 ℤ[ Four ]· x ≡ GroupStr.1g (snd Four)
      period ((i , j , k) , l , m) =
        split-power Nine (C 2 ⊕ C 3) 24 (i , j , k) (l , m)
          (split-power (C 8) (C 2 ⊕ C 3) 24 i (j , k) (repeat {C 8} i (A₈.period i))
            (split-power (C 2) (C 3) 24 j k (repeat {C 2} j (eight j)) (third k)))
          (split-power (C 2) (C 3) 24 l m (repeat {C 2} l (eight l)) (third m))
  abstract
    exponent : (x : fst A) → pos 24 ℤ[ A ]· x ≡ X.1g
    exponent x = let y = invEq (fst a) x in
      cong (pos 24 ℤ[ A ]·_) (sym (secEq (fst a) x)) ∙ sym (homPresℤ· e y (pos 24))
      ∙ cong (fst e) (period y) ∙ pres1 (snd e)

  module At {B Y W Q : Group₀} (b : GroupEquiv Five B) (y : GroupEquiv Nine Y)
    (comm : Comm A) (cb : Comm B) (s : GroupHom A B) (j : GroupHom A W) (d : GroupHom Y W)
    (bottom : (x : fst A) → isInKer j x → pos 3 ℤ[ A ]· x ≡ X.1g)
    (edge : (x : fst A) → isInKer s x → isInIm d (fst j x))
    (h : GroupHom B Q) (zero : (x : fst A) → isInKer h (fst s x))
    (c : fst B) (live : ¬ (fst h (pos 3 ℤ[ B ]· c) ≡ GroupStr.1g (snd Q))) where
    private
      module R = GroupStr (snd B)
      module U = GroupStr (snd W)
      module Z = GroupStr (snd Q)
      r = GroupEquiv→GroupHom (invGroupEquiv b)
      t = GroupEquiv→GroupHom (invGroupEquiv y)
      triple = Torsion.scale A comm 3
      bits : fst B → Fin 4
      bits u = let v = fst r (pos 3 ℤ[ B ]· u) in pair-label (snd (fst v) , snd v)
      abstract
        vanishes : (u : fst B) → fst (fst (fst r (pos 3 ℤ[ B ]· u))) ≡ (0 , tt)
        vanishes u = cong (λ z → fst (fst z)) (homPresℤ· r u (pos 3)) ∙ A₃.period (fst (fst (fst r u)))
        recover : (u v : fst B) → bits u ≡ bits v → pos 3 ℤ[ B ]· u ≡ pos 3 ℤ[ B ]· v
        recover u v p =
          let l = fst r (pos 3 ℤ[ B ]· u)
              k = fst r (pos 3 ℤ[ B ]· v)
              q = pair-label-injective {a = snd (fst l) , snd l} {b = snd (fst k) , snd k} p
          in sym (secEq (fst b) _) ∙ cong (fst (fst b))
            (≡-× (≡-× (vanishes u ∙ sym (vanishes v)) (cong fst q)) (cong snd q)) ∙ secEq (fst b) _

      V = Fin 8 × Fin 2
      incl : V → fst Y
      incl (i , k) = fst (fst y) (i , k , (0 , tt))
      δ : V → fst W
      δ v = fst d (incl v)
      abstract
        normalized : (v : fst Y) → Σ[ u ∈ V ] incl u ≡ pos 3 ℤ[ Y ]· v
        normalized v =
          let z = fst t (pos 3 ℤ[ Y ]· v)
          in (fst z , fst (snd z)) , cong (fst (fst y)) (≡-× refl (≡-× refl (sym
             (cong (λ w → snd (snd w)) (homPresℤ· t v (pos 3)) ∙ A₃.period (snd (snd (fst t v)))))))
             ∙ secEq (fst y) _

      two : Iso (Fin 4) (Fin 2 × Fin 2)
      two = invIso Iso-Fin×Fin-Fin·
      split : Iso (Fin 64) (Fin 16 × Fin 4)
      split = invIso Iso-Fin×Fin-Fin·
      first : Iso (Fin 16) V
      first = invIso Iso-Fin×Fin-Fin·
      input : Fin 64 → fst Four
      input i = let z = Iso.fun split i
                    k = Iso.fun first (fst z)
                    w = Iso.fun two (snd z)
                in (fst k , snd k , (0 , tt)) , fst w , (0 , tt)
      flag : Fin 64 → Fin 2
      flag i = snd (Iso.fun two (snd (Iso.fun split i)))
      x : Fin 64 → fst A
      x i = fst e (input i)
      shift : Fin 2 → fst B
      shift (0 , _) = R.1g
      shift (1 , _) = c
      shift (2 , ())
      z : Fin 64 → fst B
      z i = fst s (x i) R.· shift (flag i)
      label : Fin 64 → Fin 4
      label i = bits (z i)
      read : Fin 64 → fst W
      read i = fst j (x i)

      three = Torsion.scale B cb 3
      abstract
        small : (i : Fin 64) → pos 8 ℤ[ A ]· x i ≡ X.1g
        small i =
          let u = input i
              a₁ = fst (fst u)
              b₁ = fst (snd (fst u))
              c₁ = fst (snd u)
              g = split-power (C 2) (C 3) 8
          in sym (homPresℤ· e u (pos 8)) ∙ cong (fst e)
             (split-power Nine (C 2 ⊕ C 3) 8 (fst u) (snd u)
               (split-power (C 8) (C 2 ⊕ C 3) 8 a₁ (snd (fst u)) (A₈.period a₁)
                 (g b₁ (0 , tt) (eight b₁) (rUnitℤ· (C 3) (pos 8))))
               (g c₁ (0 , tt) (eight c₁) (rUnitℤ· (C 3) (pos 8)))) ∙ pres1 (snd e)

        again : (i : Fin 64) → fst triple (fst triple (x i)) ≡ x i
        again i = snd (inverse 8 3 3 1 refl) A (x i) (small i)

        distinguish : (k l : Fin 2) → fst h (fst three (shift k)) ≡ fst h (fst three (shift l)) → k ≡ l
        distinguish (0 , _) (0 , _) _ = refl
        distinguish (0 , _) (1 , _) p = Empty.rec (live (sym p ∙ cong (fst h) (pres1 (snd three)) ∙ pres1 (snd h)))
        distinguish (1 , _) (0 , _) p = Empty.rec (live (p ∙ cong (fst h) (pres1 (snd three)) ∙ pres1 (snd h)))
        distinguish (1 , _) (1 , _) _ = refl
        distinguish (2 , ()) _ _
        distinguish _ (2 , ()) _

        expand : (i : Fin 64) → fst three (z i) ≡ fst s (fst triple (x i)) R.· fst three (shift (flag i))
        expand i = pres· (snd three) (fst s (x i)) _ ∙ cong (R._· fst three (shift (flag i))) (sym (homPresℤ· s (x i) (pos 3)))

        marker : (i : Fin 64) → fst h (fst three (z i)) ≡ fst h (fst three (shift (flag i)))
        marker i = cong (fst h) (expand i) ∙ pres· (snd h) _ _
          ∙ cong (Z._· fst h (fst three (shift (flag i)))) (zero (fst triple (x i))) ∙ Z.·IdL _

        bit : (i k : Fin 64) → label i ≡ label k → flag i ≡ flag k
        bit i k p = distinguish (flag i) (flag k)
          (sym (marker i) ∙ cong (fst h) (recover (z i) (z k) p) ∙ marker k)

        same : (i k : Fin 64) → label i ≡ label k → fst s (fst triple (x i)) ≡ fst s (fst triple (x k))
        same i k p = GroupTheory.·CancelR B (fst three (shift (flag i)))
          (sym (expand i) ∙ recover (z i) (z k) p ∙ expand k
            ∙ cong (λ z₁ → fst s (fst triple (x k)) R.· fst three (shift z₁)) (sym (bit i k p)))

        cancel : (i k : Fin 64) → read i ≡ read k → input i ≡ input k
        cancel i k p =
          let t = x i X.· X.inv (x k)
              w = bottom t (pres· (snd j) _ _ ∙ cong₂ U._·_ p (presinv (snd j) _) ∙ U.·InvR _)
              v = GroupTheory.·CancelR A (X.inv (fst triple (x k)))
                (cong (fst triple (x i) X.·_) (sym (presinv (snd triple) (x k)))
                  ∙ sym (pres· (snd triple) _ _) ∙ w ∙ sym (X.·InvR _))
          in sym (retEq (fst a) (input i)) ∙ cong (invEq (fst a))
            (sym (again i) ∙ cong (fst triple) v ∙ again k) ∙ retEq (fst a) (input k)

        joint : (i k : Fin 64) → label i ≡ label k → read i ≡ read k → i ≡ k
        joint i k p q =
          let w = cancel i k q
          in isoFunInjective split i k (≡-×
            (isoFunInjective first (fst (Iso.fun split i)) (fst (Iso.fun split k))
              (cong (λ u → fst (fst u) , fst (snd (fst u))) w))
            (isoFunInjective two (snd (Iso.fun split i)) (snd (Iso.fun split k))
              (≡-× (cong (λ u → fst (snd u)) w) (bit i k p))))

        difference : (i k : Fin 64) → label i ≡ label k →
          T.∥ Σ[ v ∈ V ] δ v ≡ read i U.· U.inv (read k) ∥₁
        difference i k p =
          let u = fst triple (x i) X.· X.inv (fst triple (x k))
              w = edge u (pres· (snd s) _ _ ∙ cong₂ R._·_ (same i k p) (presinv (snd s) _) ∙ R.·InvR _)
              e₁ = pres· (snd triple) _ _ ∙ cong₂ X._·_ (again i)
                (presinv (snd triple) (fst triple (x k)) ∙ cong X.inv (again k))
          in T.map (λ { (v , t₁) → fst (normalized v) , cong (fst d) (snd (normalized v))
            ∙ homPresℤ· d v (pos 3) ∙ cong (pos 3 ℤ[ W ]·_) t₁ ∙ sym (homPresℤ· j u (pos 3))
            ∙ cong (fst j) e₁ ∙ pres· (snd j) (x i) _ ∙ cong (read i U.·_) (presinv (snd j) (x k)) }) w

      module Count = ExactPairSaturation.At {m = 3} {n = 16} {W = W}
        (product (fin-bound 8) (fin-bound 2)) δ label read joint difference
    abstract
      kernel : (v : fst Y) → isInKer d v → pos 3 ℤ[ Y ]· v ≡ GroupStr.1g (snd Y)
      kernel v p =
        let u = fst (normalized v)
            w = snd (normalized v)
            o : V
            o = (0 , tt) , (0 , tt)
            set = GroupStr.is-set (snd (C 8 ⊕ C 2))
            e₀ = pres1 (snd y)
            k = Count.injective set u o (cong (fst d) w ∙ homPresℤ· d v (pos 3)
              ∙ cong (pos 3 ℤ[ W ]·_) p ∙ rUnitℤ· W (pos 3)
              ∙ sym (pres1 (snd d)) ∙ cong (fst d) (sym e₀))
        in sym w ∙ cong incl k ∙ e₀
