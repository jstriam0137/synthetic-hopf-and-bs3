{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaRowTest where

-- The two rows need only have the three middle verticals in
-- common. Changes in the two outside verticals give Toda
-- differences. This version does not require choices of lifts
-- of homotopy classes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import SuspensionTracks using (Fixed)
open import TrackDifference
open import TodaRow using (Fits; Row)

private module TodaRowDifference where
  -- Compare any two coherent rows. Their two inner track differences
  -- satisfy a product relation. The outer squares evaluate the two
  -- differences after composition with the endomorphisms at the ends.
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc)
  open import Cubical.Foundations.Path using (compPathl-cancel)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)

  private
    abstract
      tail : {A : Type₀} {a b c d e z : A} (r : a ≡ b) (s : b ≡ c) (t : c ≡ d) (u : d ≡ e) (v : d ≡ z) →
        (r ∙ s ∙ t ∙ u) ∙ (sym u ∙ v) ≡ r ∙ s ∙ t ∙ v
      tail r s t u v = sym (assoc r _ _) ∙ cong (r ∙_) (sym (assoc s _ _)
        ∙ cong (s ∙_) (sym (assoc t _ _) ∙ cong (t ∙_) (compPathl-cancel u v)))

  module Normalize {A B C D X Z : Pointed₀} (f : B →∙ A) (g : C →∙ B)
    (k : X →∙ D) (q : Z →∙ X) (U : D →∙ A) (V : X →∙ B) (W : Z →∙ C)
    (l : (fst f ∘ fst V) ∼ (fst U ∘ fst k)) (r : (fst g ∘ fst W) ∼ (fst V ∘ fst q))
    (j : Fits (fst f) (fst g) (fst k) (fst q) (fst U) (fst V) (fst W) l r) where
    module J = Fits j using (a; commutes; d; high; low; pole)
    private
      u : J.d ≡ pt D
      u = sym (J.high (pt Z)) ∙ snd (k ∘∙ q)
      v : J.a ≡ pt A
      v = sym J.pole ∙ cong (fst U) u ∙ snd U

    low : stop {A} (fst f ∘ fst g)
    low z = J.low z ∙ v
    high : stop {D} (fst k ∘ fst q)
    high z = J.high z ∙ u

    abstract
      move : (low ▷ᵗ fst W) ≡ ((fst f ◁ᵗ r) ＊ (l ▷ᵗ fst q) ＊ push U high)
      move = funExt λ x → cong (_∙ v) (sym (funExt⁻ J.commutes x))
        ∙ tail _ _ _ J.pole (cong (fst U) u ∙ snd U)
        ∙ cong (λ z → cong (fst f) (r x) ∙ l (fst q x) ∙ z)
          (assoc _ _ _ ∙ cong (_∙ snd U) (sym (cong-∙ (fst U) (J.high x) u)))

      adjust : Fixed (idfun (typ C)) (idfun (typ A)) → Fixed (idfun (typ Z)) (idfun (typ D)) →
        (w : stop {A} (fst f ∘ fst g)) (s : stop {D} (fst k ∘ fst q)) →
        T.∥ (w ▷ᵗ fst W) ≡ ((fst f ◁ᵗ r) ＊ (l ▷ᵗ fst q) ＊ push U s) ∥₁
      adjust i j w s = T.map2 (λ p q → cong (_▷ᵗ fst W) (funExt p) ∙ move
        ∙ cong (λ z → (fst f ◁ᵗ r) ＊ (l ▷ᵗ _) ＊ push U z) (funExt q))
        (i (pt A) _ w low) (j (pt D) _ high s)

  module Center {A B C : Pointed₀} (n m o : ℕ)
    (a : isConnected 3 (typ A)) (b : isConnected 3 (typ B))
    (f : B →∙ A) (g : C →∙ B)
    (k : S₊∙ (suc m) →∙ S₊∙ (suc n)) (q : S₊∙ (suc o) →∙ S₊∙ (suc m))
    (U : S₊∙ (suc n) →∙ A) (V : S₊∙ (suc m) →∙ B) (W : S₊∙ (suc o) →∙ C)
    (u : stop {A} (fst U ∘ fst k)) (v : stop {B} (fst V ∘ fst q)) where
    module P = Before m o A a (fst q) using (module X; module Y; δ)
    module H = After o b a f using (module X; post; δ)

    open P.Y.M renaming (_·_ to _+_)

    module AtPair (l l' : (fst f ∘ fst V) ∼ (fst U ∘ fst k))
      (r r' : (fst g ∘ fst W) ∼ (fst V ∘ fst q))
      (i : Fits (fst f) (fst g) (fst k) (fst q) (fst U) (fst V) (fst W) l r)
      (j : Fits (fst f) (fst g) (fst k) (fst q) (fst U) (fst V) (fst W) l' r') where
      module I₁ = Normalize f g k q U V W l r i using (high; low; move)
      module I₂ = Normalize f g k q U V W l' r' j using (high; low; move)
      X = P.X.δ l l' u
      Y = H.X.δ r r' v
      L = P.Y.measure (I₁.low ▷ᵗ fst W) (I₂.low ▷ᵗ fst W)
      R = P.Y.measure (push U I₁.high) (push U I₂.high)

      abstract
        formula : L ≡ H.post Y + (P.X.pre o (fst q) X + R)
        formula = cong₂ P.Y.measure I₁.move I₂.move
          ∙ P.Y.finish _ _ _ _ (push f v)
          ∙ cong₂ _+_ (sym (H.δ r r' v))
            (P.Y.finish _ _ _ _ (u ▷ᵗ fst q) ∙ cong (_+ R) (sym (P.δ l l' u)))

        product : L ≡ R → H.post Y + P.X.pre o (fst q) X ≡ 1g
        product e = GroupTheory.·CancelR P.Y.G R
          (sym (·Assoc (H.post Y) (P.X.pre o (fst q) X) R) ∙ sym formula ∙ e ∙ sym (·IdL R))

  module Left {A B : Pointed₀} (n m : ℕ) (a : isConnected 3 (typ A))
    (d : A →∙ A) (f : B →∙ A) (h : S₊∙ (suc n) →∙ S₊∙ (suc n))
    (k : S₊∙ (suc m) →∙ S₊∙ (suc n))
    (U : S₊∙ (suc n) →∙ A) (V : S₊∙ (suc m) →∙ B)
    (i : Fixed (idfun (typ B)) (idfun (typ A)))
    (j : Fixed (idfun (S₊ (suc m))) (idfun (S₊ (suc n))))
    (w : stop {A} (fst d ∘ fst f)) (s : stop {S₊∙ (suc n)} (fst h ∘ fst k))
    (D : stop {A} (fst d ∘ fst U)) where
    module P = Before n m A a (fst k) using (module X; module Y; measure)
    module H = After m a a d using (post; δ)

    open P.Y.M renaming (_·_ to _+_)

    X = (fst f ∘ fst V) ∼ (fst U ∘ fst k)
    anchor : X → fst P.Y.G
    anchor x = P.Y.measure ((fst d ◁ᵗ x) ＊ (D ▷ᵗ fst k)) (w ▷ᵗ fst V)

    abstract
      difference : (x y : X) (u : P.Y.Stop (fst U ∘ fst k)) →
        H.post (P.Y.δ x y u) + anchor y ≡ anchor x
      difference x y u = cong (_+ anchor y)
        (H.δ x y u ∙ P.Y.independent _ _ _ (D ▷ᵗ fst k)) ∙ P.Y.add _ _ _

      value : ((z : fst P.X.G) → P.X.pre m (fst k) z ≡ 1g) →
        (L : S₊∙ (suc n) →∙ A) (t : (fst d ∘ fst U) ∼ (fst L ∘ fst h)) (x : X)
        (fit : Fits (fst d) (fst f) (fst h) (fst k) (fst L) (fst U) (fst V) t x)
        (N : P.X.Stop (fst L ∘ fst h)) → anchor x ≡ P.Y.measure (N ▷ᵗ fst k) (push L s)
      value kill L t x fit N = T.rec (is-set _ _) (λ e →
        cong (P.Y.measure _) e ∙ P.Y.drop (fst d ◁ᵗ x) _ _
        ∙ sym (P.Y.add _ ((t ＊ N) ▷ᵗ fst k) _)
        ∙ cong₂ _+_ (sym (P.measure D (t ＊ N)) ∙ kill (P.X.measure D (t ＊ N))) (P.Y.drop (t ▷ᵗ fst k) _ _)
        ∙ ·IdL _)
        (Normalize.adjust d f h k L U V t x fit i j w s)

  module Right {B C : Pointed₀} (m o : ℕ)
    (b : isConnected 3 (typ B)) (c : isConnected 3 (typ C))
    (g : C →∙ B) (e : C →∙ C)
    (q : S₊∙ (suc o) →∙ S₊∙ (suc m)) (p : S₊∙ (suc o) →∙ S₊∙ (suc o))
    (V : S₊∙ (suc m) →∙ B) (W : S₊∙ (suc o) →∙ C)
    (i : Fixed (idfun (typ C)) (idfun (typ B)))
    (j : Fixed (idfun (S₊ (suc o))) (idfun (S₊ (suc m))))
    (w : stop {B} (fst g ∘ fst e)) (s : stop {S₊∙ (suc m)} (fst q ∘ fst p))
    (D : stop {C} (fst W ∘ fst p)) where
    module P = Before o o B b (fst p) using (module Y; δ)
    module H = After o c b g using (module X; measure; post)

    open P.Y.M renaming (_·_ to _+_)

    X = (fst g ∘ fst W) ∼ (fst V ∘ fst q)
    anchor : X → fst P.Y.G
    anchor x = P.Y.measure ((x ▷ᵗ fst p) ＊ push V s) (push g D)

    abstract
      difference : (x y : X) (v : P.Y.Stop (fst V ∘ fst q)) →
        P.Y.pre o (fst p) (P.Y.δ x y v) + anchor y ≡ anchor x
      difference x y v = cong (_+ anchor y)
        (P.δ x y v ∙ P.Y.independent _ _ _ (push V s)) ∙ P.Y.add _ _ _

      value : ((z : fst H.X.G) → H.post z ≡ 1g) →
        (R : S₊∙ (suc o) →∙ C) (x : X) (t : (fst e ∘ fst R) ∼ (fst W ∘ fst p))
        (fit : Fits (fst g) (fst e) (fst q) (fst p) (fst V) (fst W) (fst R) x t)
        (N : H.X.Stop (fst e ∘ fst R)) → anchor x ≡ P.Y.measure (w ▷ᵗ fst R) (push g N)
      value kill R x t fit N = T.rec (is-set _ _) (λ eq → sym (
        cong (λ z → P.Y.measure z (push g N)) eq
        ∙ sym (P.Y.add _ (push g (t ＊ D)) _)
        ∙ cong₂ _+_ (cong (P.Y.measure _) change ∙ P.Y.drop (fst g ◁ᵗ t) _ _)
          (sym (H.measure (t ＊ D) N) ∙ kill (H.X.measure (t ＊ D) N)) ∙ ·IdR _))
        (Normalize.adjust g e q p V W R x t fit i j w s)
        where
        change : push g (t ＊ D) ≡ ((fst g ◁ᵗ t) ＊ push g D)
        change = funExt λ z → cong (_∙ snd g) (cong-∙ (fst g) (t z) (D z)) ∙ sym (assoc _ _ _)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using (suspFun∙; north; south; merid)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open TodaRowDifference using (module Left; module Center; module Right)
import HigherStems.Toda as Toda
open ST using (∣_∣₂)

S : ℕ → Pointed₀
S n = S₊∙ (suc n)

pre : {A : Pointed₀} {n m : ℕ} (f : S n →∙ S m) →
  fst (π'Gr (suc m) A) → fst (π'Gr (suc n) A)
pre f = ST.map (_∘∙ suspFun∙ (fst f))

post : {A B : Pointed₀} {n : ℕ} (f : A →∙ B) →
  fst (π'Gr (suc n) A) → fst (π'Gr (suc n) B)
post {n = n} f = fst (π'∘∙Hom (suc n) f)

private
  variable X₀ Y₀ : Pointed₀
  Zero : (X₀ →∙ Y₀) → Type₀
  Zero {X₀} {Y₀} f = ∣ f ∣₂ ≡ ∣ const∙ X₀ Y₀ ∣₂

  Null : (X₀ →∙ Y₀) → Type₀
  Null {X₀} {Y₀} f = f ≡ const∙ X₀ Y₀

  choose : {f : X₀ →∙ Y₀} → Zero f → T.∥ Null f ∥₁
  choose = Iso.fun ST.PathIdTrunc₀Iso

  forget : {f : X₀ →∙ Y₀} → Null f → stop {Y₀} (fst f)
  forget t x i = fst (t i) x

  Unique : (A B : Pointed₀) → Type₀
  Unique A B = Fixed (idfun (typ A)) (idfun (typ B))

  member : {A B C : Pointed₀} {m : ℕ} (a : isConnected 3 (typ A))
    (f : B →∙ A) (g : C →∙ B) (k : S m →∙ C)
    (l : Null (f ∘∙ g)) (r : Null (g ∘∙ k)) → Toda.Bracket.Member f g k
      (At.measure m A a (forget l ▷ᵗ fst k) (push f (forget r)))
  member a f g k l r = T.∣ (l , r) , cong ∣_∣₂
    (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)) ∣₁

module AtRows {A B : Pointed₀} {c n m o : ℕ}
    (d : A →∙ A) (f : B →∙ A) (g : S c →∙ B) (e : S c →∙ S c)
    (h : S n →∙ S n) (k : S m →∙ S n) (q : S o →∙ S m) (p : S o →∙ S o)
    (L U : S n →∙ A) (V : S m →∙ B) (W R : S o →∙ S c) where

  module G = GroupStr (snd (π'Gr (suc m) A))
  module H = GroupStr (snd (π'Gr (suc o) B))
  module D = GroupStr (snd (π'Gr (suc o) A))

  record Conditions : Type₀ where
    field
      ca : isConnected 3 (typ A)
      cb : isConnected 3 (typ B)
      cc : isConnected 3 (typ (S c))
      cn : isConnected 3 (typ (S n))
      df : Zero (d ∘∙ f)
      ge : Zero (g ∘∙ e)
      hk : Zero (h ∘∙ k)
      qp : Zero (q ∘∙ p)
      Uk : Zero (U ∘∙ k)
      Vq : Zero (V ∘∙ q)
      dU : Zero (d ∘∙ U)
      Wp : Zero (W ∘∙ p)
      Lh : Zero (L ∘∙ h)
      Uh : Zero (U ∘∙ h)
      eW : Zero (e ∘∙ W)
      eR : Zero (e ∘∙ R)
      low₁ : Unique B A
      low₂ : Unique (S c) B
      high₁ : Unique (S m) (S n)
      high₂ : Unique (S o) (S m)
      right₁ : (z : fst (π'Gr (suc n) A)) → pre k z ≡ G.1g
      left₂ : (z : fst (π'Gr (suc o) (S c))) → post g z ≡ H.1g
      before : (z : fst (π'Gr (suc c) A)) → pre W z ≡ D.1g
      after : (z : fst (π'Gr (suc o) (S n))) → post U z ≡ D.1g

  record Output : Type₀ where
    field
      X : fst (π'Gr (suc m) A)
      Y : fst (π'Gr (suc o) B)
      old₁ : Toda.Bracket.Candidate U h k
      new₁ : Toda.Bracket.Candidate L h k
      old₂ : Toda.Bracket.Candidate g e W
      new₂ : Toda.Bracket.Candidate g e R
      product : post f Y D.· pre q X ≡ D.1g
      first : post d X G.· fst new₁ ≡ fst old₁
      last : pre p Y H.· fst new₂ ≡ fst old₂

  Rows : (S n →∙ A) → (S o →∙ S c) → Type₀
  Rows l r = Row (fst d) (fst f) (fst g) (fst e)
    (fst h) (fst k) (fst q) (fst p) (fst l) (fst U) (fst V) (fst W) (fst r)

  module With (i : Conditions) (j : Rows U W) (t : Rows L R) where
    open Conditions i
    private module J = Row j
    module T₁ = Row t using (center; first; last; left; right; second; third)
    open Output

    private
      module Calculate
        (a₁ : Null (d ∘∙ f)) (a₂ : Null (g ∘∙ e))
        (b₁ : Null (h ∘∙ k)) (b₂ : Null (q ∘∙ p))
        (u : Null (U ∘∙ k)) (v : Null (V ∘∙ q))
        (u' : Null (d ∘∙ U)) (v' : Null (W ∘∙ p))
        (l : Null (L ∘∙ h)) (l' : Null (U ∘∙ h)) (r : Null (e ∘∙ W)) (r' : Null (e ∘∙ R)) where
        module M = Center n m o ca cb f g k q U V W (forget u) (forget v) using (module AtPair)
        module C = M.AtPair J.second T₁.second J.third T₁.third J.center T₁.center
          using (module I₁; module I₂; X; Y; product)
        module P = Left n m ca d f h k U V low₁ high₁ (forget a₁) (forget b₁) (forget u')
          using (difference; value)
        module Q = Right m o cb cc g e q p V W low₂ high₂ (forget a₂) (forget b₂) (forget v')
          using (difference; value)
        module Z = Before c o A ca (fst W) using (module X; measure)
        module Z' = After o cn ca U using (module X; measure)
        result : Output
        X result = C.X
        Y result = C.Y
        old₁ result = _ , member ca U h k l' b₁
        new₁ result = _ , member ca L h k l b₁
        old₂ result = _ , member cb g e W a₂ r
        new₂ result = _ , member cb g e R a₂ r'
        product result = C.product (sym (Z.measure C.I₁.low C.I₂.low)
          ∙ before (Z.X.measure C.I₁.low C.I₂.low)
          ∙ sym (after (Z'.X.measure C.I₁.high C.I₂.high)) ∙ Z'.measure C.I₁.high C.I₂.high)
        first result = cong (post d C.X G.·_) (sym (P.value right₁ L T₁.first T₁.second T₁.left (forget l)))
          ∙ P.difference J.second T₁.second (forget u)
          ∙ P.value right₁ U J.first J.second J.left (forget l')
        last result = cong (pre p C.Y H.·_) (sym (Q.value left₂ R T₁.third T₁.last T₁.right (forget r')))
          ∙ Q.difference J.third T₁.third (forget v)
          ∙ Q.value left₂ W J.third J.last J.right (forget r)

    abstract
      obtain : T.∥ Output ∥₁
      obtain = T.rec3 T.squash₁ (λ a b c →
        T.rec3 T.squash₁ (λ d e f →
        T.rec3 T.squash₁ (λ g h k →
        T.rec3 T.squash₁ (λ l m n → T.∣ Calculate.result a b c d e f g h k l m n ∣₁)
          (choose Uh) (choose eW) (choose eR))
          (choose dU) (choose Wp) (choose Lh))
          (choose qp) (choose Uk) (choose Vq))
          (choose df) (choose ge) (choose hk)
