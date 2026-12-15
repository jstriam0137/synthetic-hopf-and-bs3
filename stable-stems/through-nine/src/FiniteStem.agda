{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteStem where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_·_ to _*_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-·-cancelʳ; <-asym'; <≤-trans)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<; <→<ᵗ)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero; any?; toℕ-injective)
open import Cubical.Data.Fin.Properties using (discreteFin; pigeonhole; Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; Labels; finite-choice; image-surjection; pair-label; pair-label-injective)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import EightDescent using (A₉)
open import SuspensionImage using (module Descent)
open Descent using (sixfold)


-- For each occupied label in the finite family, choose a reference
-- member. Record the image of the difference from that reference by
-- a second label. This does not require decidable equality on G.
module Cover (m : ℕ) {A G : Group₀} (f : GroupHom A G)
  {V : Type₀} (map : V → fst G)
  (onto : (t : fst G) → PT.∥ Σ[ v ∈ V ] (map v ≡ t) ∥₁)
  (char : V → Fin 4)
  (realization : (x y : V) → char x ≡ char y →
    isInIm f (GroupStr._·_ (snd G) (map x) (GroupStr.inv (snd G) (map y)))) where
  private
    open GroupStr (snd G)
    module Family {n} (v : Fin (suc n) → V) where
      label = char ∘ v

      index : Fin 4 → Fin (suc n)
      index a with any? (λ i → discreteFin (label i) a)
      ... | yes (i , _) = i
      ... | no _ = fzero

      occupied : (i : Fin (suc n)) → label i ≡ label (index (label i))
      occupied i with any? (λ j → discreteFin (label j) (label i))
      ... | yes (j , p) = sym p
      ... | no absent = Empty.rec (absent (i , refl))

      reference = map ∘ v ∘ index
      Lift : Fin (suc n) → Type₀
      Lift i = Σ[ a ∈ fst A ] fst f a ≡ map (v i) · inv (reference (label i))

      combine : (u : (i : Fin (suc n)) → Lift i) →
        Labels m (λ i → fst f (fst (u i))) → Labels (4 * m) (map ∘ v)
      combine u (inner , controls) = (λ i → pair-label (label i , inner i)) , agree
        where
        agree : (i j : Fin (suc n)) →
          pair-label (label i , inner i) ≡ pair-label (label j , inner j) → map (v i) ≡ map (v j)
        agree i j p = GroupTheory.·CancelR G (inv (reference (label i)))
          (sym (snd (u i)) ∙ controls i j (cong snd both) ∙ snd (u j)
            ∙ cong (λ k → map (v j) · inv (reference k)) (sym (cong fst both)))
          where
          both : (label i , inner i) ≡ (label j , inner j)
          both = pair-label-injective p

      bound-family : ImageBound m (fst f) → PT.∥ Labels (4 * m) (map ∘ v) ∥₁
      bound-family small = PT.rec PT.squash₁
        (λ u → PT.map (combine u) (small (suc n) (λ i → fst (u i))))
        (finite-choice {P = Lift} (λ i → realization (v i) (v (index (label i))) (occupied i)))

    labels : ImageBound m (fst f) → ImageBound (4 * m) map
    labels small zero v = PT.∣ (λ ()) , (λ ()) ∣₁
    labels small (suc n) v = Family.bound-family v small

  abstract
    bound : ImageBound m (fst f) → Bound (4 * m) (fst G)
    bound small = image-surjection map onto (labels small)

abstract
  bound : ImageBound 8 (fst sixfold) → Bound 32 (fst A₉)
  bound = Cover.bound 8 sixfold Descent.value Descent.cover Descent.label Descent.same

-- Cancel a positive finite factor in a family bound. We compare only
-- finite labels, since equality of the elements of X need not be decidable.
module Cancel (k d : ℕ) where
  private
    D = Fin (suc d)
    L = Fin (k * suc d)

    Sound : {X : Type₀} {n : ℕ} → (Fin n → X) → (Fin n → D → L) → Type₀
    Sound {X} {n} f c = (i j : Fin n) (b e : D) →
      c i b ≡ c j e → f i ≡ f j

    record Reps {X : Type₀} {n : ℕ} (f : Fin n → X) (c : Fin n → D → L) : Type₀ where
      constructor reps
      field
        m : ℕ
        r : Fin m → Fin n
        separate : (i j : Fin m) (b e : D) → c (r i) b ≡ c (r j) e → i ≡ j
        cover : (i : Fin n) → Σ[ j ∈ Fin m ] (f i ≡ f (r j))

    -- Keep a new representative exactly when no label is shared
    -- with any previously selected representative.
    module Extend {X : Type₀} {n : ℕ} (f : Fin (suc n) → X)
                  (c : Fin (suc n) → D → L) (sound : Sound f c)
                  (tail : Reps (f ∘ fsuc) (c ∘ fsuc)) where
      open Reps tail

      old : Fin m → Fin (suc n)
      old = fsuc ∘ r

      grow : Fin (suc m) → Fin (suc n)
      grow (zero , _) = fzero
      grow (suc i , p) = old (i , p)

      reuse : (j : Fin m) → f fzero ≡ f (old j) →
              (i : Fin (suc n)) → Σ[ t ∈ Fin m ] (f i ≡ f (old t))
      reuse j eq (zero , tt) = j , eq
      reuse j eq (suc i , p) = cover (i , p)

      added : (i : Fin (suc n)) → Σ[ t ∈ Fin (suc m) ] (f i ≡ f (grow t))
      added (zero , tt) = fzero , refl
      added (suc i , p) = let j , q = cover (i , p) in fsuc j , q

      apart : ((j : Fin m) (b e : D) → ¬ c fzero b ≡ c (old j) e) →
              (i j : Fin (suc m)) (b e : D) → c (grow i) b ≡ c (grow j) e → i ≡ j
      apart nz (zero , tt) (zero , tt) b e p = refl
      apart nz (zero , tt) (suc j , q) b e p = Empty.rec (nz (j , q) b e p)
      apart nz (suc i , q) (zero , tt) b e p = Empty.rec (nz (i , q) e b (sym p))
      apart nz (suc i , p) (suc j , q) b e eq = cong fsuc (separate (i , p) (j , q) b e eq)

      step : Reps f c
      step with any? {n = m} (λ j → any? {n = suc d}
                  (λ b → any? {n = suc d} (λ e → discreteFin (c fzero b) (c (old j) e))))
      ... | yes (j , b , e , eq) =
        reps m old separate (reuse j (sound fzero (old j) b e eq))
      ... | no none = reps (suc m) grow (apart (λ j b e p → none (j , b , e , p))) added

    greedy : {X : Type₀} (n : ℕ) (f : Fin n → X) (c : Fin n → D → L) →
             Sound f c → Reps f c
    greedy zero f c p = reps 0 (λ ()) (λ ()) (λ ())
    greedy (suc n) f c p = Extend.step f c p
      (greedy n (f ∘ fsuc) (c ∘ fsuc) (λ i j → p (fsuc i) (fsuc j)))

    module Read {X : Type₀} {n : ℕ} (f : Fin n → X)
                (c : Fin n → D → L) (unique : (i : Fin n) (b e : D) → c i b ≡ c i e → b ≡ e)
                (rows : Reps f c) where
      open Reps rows

      -- All m * (d + 1) labels on these representatives are distinct.
      index : Iso (Fin m × D) (Fin (m * suc d))
      index = Iso-Fin×Fin-Fin·

      colour : Fin m × D → L
      colour (i , b) = c (r i) b

      same : (u v : Fin m × D) → colour u ≡ colour v → u ≡ v
      same (i , b) (j , e) p = ≡-× eq (unique (r i) b e (p ∙ cong (λ j → c (r j) e) (sym eq)))
        where
        eq : i ≡ j
        eq = separate i j b e p

      small : m ≤ k
      small = ≤-·-cancelʳ {m = m} {k = d} {n = k} (<-asym' λ p →
        let i , j , ne , eq = pigeonhole p (colour ∘ Iso.inv index)
        in ne (sym (Iso.sec index i)
             ∙ cong (Iso.fun index) (same (Iso.inv index i) (Iso.inv index j) eq)
             ∙ Iso.sec index j))

      embed : Fin m → Fin k
      embed (i , p) = i , <→<ᵗ (<≤-trans (<ᵗ→< {n = i} {m = m} p) small)

      labels : Labels k f
      labels = (λ i → embed (fst (cover i))) , λ i j p →
        snd (cover i) ∙ cong (f ∘ r) (toℕ-injective {k = m} (cong fst p)) ∙ sym (snd (cover j))

  abstract
    cancel : {A G : Group₀} (h : GroupHom A G) (onto : isSurjective h)
      (w : D → fst A) (distinct : (b e : D) → w b ≡ w e → b ≡ e)
      (killed : (b : D) → isInKer h (w b)) →
      Bound (k * suc d) (fst A) → Bound k (fst G)
    cancel {A} {G} h onto w distinct killed small = image-surjection (fst h) onto smaller
      where
      module P = GroupStr (snd A)
      module Q = GroupStr (snd G)
      smaller : ImageBound k (fst h)
      smaller n f = PT.map reduce (small (n * suc d) both)
        where
        index : Iso (Fin n × D) (Fin (n * suc d))
        index = Iso-Fin×Fin-Fin·

        evaluate : Fin n × D → fst A
        evaluate (i , b) = f i P.· w b

        both : Fin (n * suc d) → fst A
        both = evaluate ∘ Iso.inv index

        project : (i : Fin n) (b : D) → fst h (evaluate (i , b)) ≡ fst h (f i)
        project i b = IsGroupHom.pres· (snd h) (f i) (w b)
          ∙ cong (fst h (f i) Q.·_) (killed b) ∙ Q.·IdR _

        reduce : Labels (k * suc d) both → Labels k (fst h ∘ f)
        reduce (label , ctrl) = Read.labels (fst h ∘ f) c unique (greedy n (fst h ∘ f) c sound)
          where
          c : Fin n → D → L
          c i b = label (Iso.fun index (i , b))

          lifts : (i j : Fin n) (b e : D) → c i b ≡ c j e → evaluate (i , b) ≡ evaluate (j , e)
          lifts i j b e eq =
            cong evaluate (sym (Iso.ret index (i , b)))
            ∙ ctrl (Iso.fun index (i , b)) (Iso.fun index (j , e)) eq
            ∙ cong evaluate (Iso.ret index (j , e))

          unique : (i : Fin n) (b e : D) → c i b ≡ c i e → b ≡ e
          unique i b e eq = distinct b e (GroupTheory.·CancelL A (f i) (lifts i i b e eq))

          sound : Sound (fst h ∘ f) c
          sound i j b e eq = sym (project i b) ∙ cong (fst h) (lifts i j b e eq) ∙ project j e

open import CriticalSuspension using (module Square)
private
  module S = Square
  module P = GroupStr (snd S.G)

  w : Fin 2 → fst S.G
  w (zero , tt) = P.1g
  w (1 , tt) = S.square
  w (suc (suc _) , p) = Empty.rec p

  distinct : (b e : Fin 2) → w b ≡ w e → b ≡ e
  distinct (zero , tt) (zero , tt) p = refl
  distinct (1 , tt) (1 , tt) p = refl
  distinct (zero , tt) (1 , tt) p = Empty.rec (S.nonzero (sym p))
  distinct (1 , tt) (zero , tt) p = Empty.rec (S.nonzero p)
  distinct (suc (suc _) , q) _ p = Empty.rec q
  distinct _ (suc (suc _) , q) p = Empty.rec q

  killed : (b : Fin 2) → isInKer S.E (w b)
  killed (zero , tt) = IsGroupHom.pres1 (snd S.E)
  killed (1 , tt) = S.square-suspends-to-zero
  killed (suc (suc _) , q) = Empty.rec q

abstract
  halve : Bound 32 (fst A₉) → Bound 16 (fst S.GΣ)
  halve = Cancel.cancel 16 1 S.E S.suspension-onto w distinct killed

  stable : ImageBound 8 (fst sixfold) → Bound 16 (fst S.GΣ)
  stable small = halve (bound small)

-- Doubling removes both coset coordinates at once. The Hopf
-- generator has order two and the even James correction
-- leaves a class coming from S⁵.
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
import SixDescent as Six
import EightDescent as Eight

private
  module A = Descent.A
  open IsGroupHom
  double = Torsion.scale A₉ (π'-comm 15 {A = S₊∙ 9}) 2

  abstract
    correction : {U G H K : Group₀} (i : GroupHom U G) (p : GroupHom G H) (h : GroupHom G K) →
      ((x : fst G) → isInKer p x → isInIm i x) →
      ((y : fst H) → PT.∥ Σ[ r ∈ fst G ] (fst p r ≡ pos 2 ℤ[ H ]· y) × isInKer h r ∥₁) →
      (v : fst G) → PT.∥ Σ[ b ∈ fst U ] fst h (fst i b) ≡ pos 2 ℤ[ K ]· fst h v ∥₁
    correction {G = G} {H} {K} i p h exact correct v =
      PT.rec PT.squash₁ (λ { (r , q , t) →
        PT.map (λ { (b , u) → b , cong (fst h) u ∙ pres· (snd h) d (M.inv r)
          ∙ cong (fst h d O.·_) (presinv (snd h) r ∙ cong O.inv t ∙ GroupTheory.inv1g K)
          ∙ O.·IdR _ ∙ homPresℤ· h v (pos 2) })
          (exact (d M.· M.inv r) (pres· (snd p) d (M.inv r)
            ∙ cong₂ N._·_ (homPresℤ· p v (pos 2)) (presinv (snd p) r ∙ cong N.inv q)
            ∙ N.·InvR _)) }) (correct (fst p v))
      where
      module M = GroupStr (snd G)
      module N = GroupStr (snd H)
      module O = GroupStr (snd K)
      d : fst G
      d = pos 2 ℤ[ G ]· v

    twice-stage : (v : A.Stage) → isInIm sixfold (fst double (fst A.h v))
    twice-stage v = PT.rec PT.squash₁ (λ { (b , u) → PT.map (λ { (a , z) → a ,
      cong (fst A.lower) z ∙ cong (fst A.upper) (sym (Six.R.realize-bottom b)) ∙ u })
        (Descent.onto-five b) })
      (correction Six.i Six.p A.h (Six.R.exact (0 , refl)) A.correct v)

    erase : (b : Fin 2) (v : A.Stage) →
      fst double (Descent.value (b , v)) ≡ fst double (fst A.h v)
    erase (0 , tt) v = cong (fst double) (P.·IdR _)
    erase (1 , tt) v = pres· (snd double) (fst A.h v) (fst Eight.E₈ Eight.ση₈)
      ∙ cong (fst double (fst A.h v) P.·_) (sym (homPresℤ· Eight.E₈ Eight.ση₈ (pos 2))
         ∙ cong (fst Eight.E₈) Eight.Product.twice ∙ pres1 (snd Eight.E₈))
      ∙ P.·IdR _
    erase (suc (suc _) , p) _ = Empty.rec p

abstract
  twice : (x : fst A₉) → isInIm sixfold (pos 2 ℤ[ A₉ ]· x)
  twice x = PT.rec PT.squash₁ (λ { ((b , v) , q) →
    PT.map (λ { (a , t) → a , t ∙ sym (erase b v) ∙ cong (fst double) q })
      (twice-stage v) }) (Descent.cover x)


private
  abstract
    lift-period : {G H : Group₀} (f : GroupHom G H) (n : ℕ) →
      ((x : fst H) → isInIm f (pos 2 ℤ[ H ]· x)) →
      ((a : fst G) → pos n ℤ[ H ]· fst f a ≡ GroupStr.1g (snd H)) →
      Exponent (n * 2) H
    lift-period {H = H} f n lift₂ e x = PT.rec (GroupStr.is-set (snd H) _ _) (λ { (a , t) →
      multiply H x n 2 ∙ cong (pos n ℤ[ H ]·_) (sym t) ∙ e a }) (lift₂ x)

    push-period : {G H : Group₀} (f : GroupHom G H) (n : ℕ) →
      isSurjective f → Exponent n G → Exponent n H
    push-period {H = H} f n onto e x = PT.rec (GroupStr.is-set (snd H) _ _) (λ { (a , p) →
      cong (pos n ℤ[ H ]·_) (sym p) ∙ sym (homPresℤ· f a (pos n))
      ∙ cong (fst f) (e a) ∙ pres1 (snd f) }) (onto x)

abstract
  upstairs : ((a : fst Descent.D.A₃) → pos 8 ℤ[ A₉ ]· fst sixfold a ≡ 1π' 17) →
    Exponent 16 A₉
  upstairs = lift-period sixfold 8 twice

  downstairs : Exponent 16 A₉ → Exponent 16 S.GΣ
  downstairs = push-period S.E 16 S.suspension-onto
