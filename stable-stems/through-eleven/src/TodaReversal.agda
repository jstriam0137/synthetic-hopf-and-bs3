{-# OPTIONS --safe --cubical --guardedness #-}
module TodaReversal where

-- Precomposition reverses the order of the three maps. Its two
-- induced nullhomotopies traverse the original Toda loop backwards.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
  using (isHomogeneous; isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; invSusp; suspFun∙;
  ΩSuspAdjointIso; fromSusp→toΩ)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import HigherStems.Toda as Toda
import TodaLifting as Lift
import HigherStems.TodaNaturality as Natural
open import HigherStems.TodaNullVariation using (module Adjunct)

module Dual (W : Pointed₀) where
  Maps : Pointed₀ → Pointed₀
  Maps A = A →∙ W ∙

  pull : {A B : Pointed₀} → (A →∙ B) → typ (Maps B) → typ (Maps A)
  pull f u = u ∘∙ f

  -- A choice of the basepoint path of precomposition. We adjust it
  -- along the given nullhomotopies so both induced paths are pointed.
  Mark : {A B : Pointed₀} → (A →∙ B) → Type₀
  Mark {A} {B} f = pull f (pt (Maps B)) ≡ pt (Maps A)

  Plain : {A B : Pointed₀} (f : A →∙ B) → Mark f → Type₀
  Plain {A} f e = (a : typ A) → (λ i → fst (e i) a) ≡ refl

  initial : {A B : Pointed₀} (f : A →∙ B) → Mark f
  initial f = ΣPathP (refl , sym (rUnit refl))

  pre : {A B : Pointed₀} → (A →∙ B) → Maps B →∙ Maps A
  pre f = pull f , initial f

  -- A mapping space out of a suspension is a loop space.
  abstract
    homogeneous : (A : Pointed₀) → isHomogeneous (Maps (Susp∙ (typ A)))
    homogeneous A = subst isHomogeneous
      (ua∙ {A = (pt (Maps A) ≡ pt (Maps A)) , refl}
        (isoToEquiv (Adjunct.comparison A W)) (Adjunct.unit A W))
      (isHomogeneousPath _ _)

  module Pair {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C)
    (p : f ∘∙ g ≡ const∙ B D) (e : Mark f) where
    apply : (u : D →∙ W) → pull g (pull f u) ≡ pt (Maps B)
    apply u = ∘∙-assoc u f g ∙ cong (u ∘∙_) p ∙ snd (post∘∙ B u)

    apply-at : (u : D →∙ W) (x : typ B) →
      (λ i → fst (apply u i) x) ≡ cong (fst u) (λ i → fst (p i) x) ∙ snd u
    apply-at u x =
      cong-∙ (λ t → fst t x) (∘∙-assoc u f g) (cong (u ∘∙_) p ∙ snd (post∘∙ B u))
      ∙ cong (refl ∙_) (cong-∙ (λ t → fst t x) (cong (u ∘∙_) p) (snd (post∘∙ B u)))
      ∙ sym (lUnit _)

    private
      t = cong (pull g) e
      r = apply (pt (Maps D))

    next : Mark g
    next = sym t ∙ r

    plain : Plain f e → Plain g next
    plain simple x = cong-∙ (λ m → fst m x) (sym t) r
      ∙ cong₂ _∙_ (cong sym (simple (fst g x)))
        (apply-at (pt (Maps D)) x ∙ sym (rUnit refl))
      ∙ sym (rUnit refl)

    null : (pull g , next) ∘∙ (pull f , e) ≡ const∙ (Maps D) (Maps B)
    null = ΣPathP (funExt apply , cancel ◁ (λ i j → r (i ∨ j)))
      where
      cancel : t ∙ next ≡ r
      cancel = assoc t (sym t) r ∙ cong (_∙ r) (rCancel t) ∙ sym (lUnit r)

-- Transpose the two variables and reverse the suspension coordinate.
-- Normalization by the base meridian makes this operation defined
-- on *all* maps, so it descends directly to homotopy classes.
module Exchange (X A W : Pointed₀) where
  open Dual W
  module Ad = Adjunct A W
  Domain = Susp∙ (typ X) →∙ Maps A
  Range = X →∙ Maps (Susp∙ (typ A))

  travel : (t : Domain) → (x : typ X) → pt (Maps A) ≡ fst t south
  travel t x = sym (snd t) ∙ cong (fst t) (merid x)

  loop : Domain → typ X → pt (Maps A) ≡ pt (Maps A)
  loop t x = travel t x ∙ sym (travel t (pt X))

  transpose : Domain → Range
  fst (transpose t) x = Ad.map (sym (loop t x))
  snd (transpose t) = cong (λ p → Ad.map (sym p)) (rCancel (travel t (pt X))) ∙ Ad.unit

  classes = ST.map transpose

  -- Normalization by travel gives exactly the suspension adjunct.
  -- This also shows that transposition reflects equality of classes.
  private
    adj = ΩSuspAdjointIso {A = X} {B = Maps A}

    abstract
      normal : (t : Domain) (x : typ X) → fst (Iso.inv adj t) x ≡ loop t x
      normal t x = doubleCompPath≡compPath (sym p) _ p
        ∙ cong (λ r → sym p ∙ r ∙ p)
          (cong-∙ (fst t) (merid x) (sym (merid (pt X))))
        ∙ cong (sym p ∙_) (sym (assoc a (sym b) p))
        ∙ assoc (sym p) a (sym b ∙ p)
        ∙ cong (travel t x ∙_) (sym (symDistr (sym p) b))
        where
        p : fst t north ≡ pt (Maps A)
        p = snd t
        a b : fst t north ≡ fst t south
        a = cong (fst t) (merid x)
        b = cong (fst t) (merid (pt X))

      recover : (t : Domain) (x : typ X) →
        fst (Iso.inv adj t) x ≡ sym (Iso.inv Ad.comparison (fst (transpose t) x))
      recover t x = normal t x ∙ cong sym (sym (Iso.ret Ad.comparison (sym (loop t x))))

  abstract
    injective : (t u : Domain) → transpose t ≡ transpose u → t ≡ u
    injective t u eq = sym (Iso.sec adj t) ∙ cong (Iso.fun adj)
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        recover t x ∙ cong (λ f → sym (Iso.inv Ad.comparison (fst f x))) eq
          ∙ sym (recover u x))) ∙ Iso.sec adj u

    faithful : (t u : ST.∥ Domain ∥₂) → classes t ≡ classes u → t ≡ u
    faithful = ST.elim2 (λ t u → isProp→isSet (isPropΠ-eq t u))
      (λ t u eq → T.rec (ST.squash₂ _ _) (λ e → cong ∣_∣₂ (injective t u e))
        (Iso.fun ST.PathIdTrunc₀Iso eq))
      where
      isPropΠ-eq : (t u : ST.∥ Domain ∥₂) → isProp (classes t ≡ classes u → t ≡ u)
      isPropΠ-eq t u p q = funExt λ _ → ST.squash₂ t u _ _

-- Restriction to a family of test maps commutes with transposition.
module Restrict {Y X A W : Pointed₀} (k : Y →∙ X) where
  module In = Exchange X A W
  module Out = Exchange Y A W

  private
    along : (t : In.Domain) (y : typ Y) →
      Out.travel (t ∘∙ suspFun∙ (fst k)) y ≡ In.travel t (fst k y)
    along t y = cong (λ p → sym p ∙ cong (fst t) (merid (fst k y))) (sym (lUnit (snd t)))

  abstract
    natural : (t : In.Domain) →
      Out.transpose (t ∘∙ suspFun∙ (fst k)) ≡ In.transpose t ∘∙ k
    natural t = →∙Homogeneous≡ (Dual.homogeneous W A) (funExt λ y →
      cong (λ r → Adjunct.map A W (sym r))
        (cong₂ _∙_ (along t y) (cong sym (along t (pt Y) ∙ cong (In.travel t) (snd k)))))

private
  -- Inverse loops with a common change of basepoint.
  flip : {X : Type₀} {x y : X} (s t : x ≡ y) {z : X} (r : y ≡ z) →
    Square (sym (sym s ∙ t)) (sym (t ∙ r) ∙ s ∙ r) r r
  flip s t = J (λ z r → Square (sym (sym s ∙ t)) (sym (t ∙ r) ∙ s ∙ r) r r)
    (symDistr (sym s) t ∙ cong₂ _∙_ (cong sym (rUnit t)) (rUnit s))

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B)
  (W : Pointed₀) where
  module Source = Toda.Bracket f g h
  open Dual W

  module Swap = Exchange (Maps D) A W

  module With (p : Source.LeftNull) (q : Source.RightNull) where
    module L = Pair f g p (initial f)
    module R = Pair g h q L.next

    f* : Maps D →∙ Maps C
    f* = pull f , initial f
    g* : Maps C →∙ Maps B
    g* = pull g , L.next
    h* : Maps B →∙ Maps A
    h* = pull h , R.next
    module Target = Toda.Bracket h* g* f*

    reversed : Target.Candidate
    reversed = Target.from-choices (R.null , L.null)

    private
      last : Plain h R.next
      last = R.plain (L.plain (λ _ → refl))

    module At (u : D →∙ W) (a : typ A) where
      eval : (A →∙ W) → typ W
      eval v = fst v a

      P : fst f (fst g (fst h a)) ≡ pt D
      P i = fst (p i) (fst h a)
      Q : fst g (fst h a) ≡ pt C
      Q i = fst (q i) a

      s t : fst u (fst f (fst g (fst h a))) ≡ fst u (pt D)
      s = cong (fst u) P
      t = cong (fst u) (cong (fst f) Q ∙ snd f)

      private
        first : (λ i → fst (R.null i .fst (pull f u)) a) ≡ t ∙ snd u
        first = R.apply-at (pull f u) a ∙ assoc _ _ _
          ∙ cong (_∙ snd u) (sym (cong-∙ (fst u) (cong (fst f) Q) (snd f)))

        second : (λ i → fst (L.null i .fst u) (fst h a)) ≡ s ∙ snd u
        second = L.apply-at u (fst h a)

      original : cong (fst u) (Source.loop p q a) ≡ sym s ∙ t
      original = cong-∙ (fst u) (sym P) (cong (fst f) Q ∙ snd f)

      opposite : cong eval (Target.loop R.null L.null u) ≡
        sym (t ∙ snd u) ∙ s ∙ snd u
      opposite = cong-∙ eval (sym (R.apply (pull f u)))
          (cong (pull h) (L.apply u) ∙ R.next)
        ∙ cong₂ _∙_ (cong sym first) (cong-∙ eval (cong (pull h) (L.apply u)) R.next
          ∙ cong₂ _∙_ second (last a) ∙ sym (rUnit _))

      square : Square (sym (cong (fst u) (Source.loop p q a)))
        (cong eval (Target.loop R.null L.null u)) (snd u) (snd u)
      square = subst2 (λ v w → Square v w (snd u) (snd u))
        (sym (cong sym original)) (sym opposite) (flip s t (snd u))

    -- Swap the two arguments of a representative with both poles
    -- fixed. Evaluation is on the underlying maps at every meridian.
    transpose : (D →∙ W) → Susp∙ (typ A) →∙ W
    fst (transpose u) north = pt W
    fst (transpose u) south = pt W
    fst (transpose u) (merid a i) = fst (Target.loop R.null L.null u i) a
    snd (transpose u) = refl

    abstract
      compares : (u : D →∙ W) (x : Susp (typ A)) →
        fst u (fst (Source.representative p q) (invSusp x)) ≡ fst (transpose u) x
      compares u north = snd u
      compares u south = snd u
      compares u (merid a i) j = At.square u a j i

    private
      rev = Target.representative R.null L.null

      at-base : (a : typ A) → cong (At.eval (pt (Maps D)) a)
        (Swap.travel rev (pt (Maps D))) ≡ refl
      at-base a = cong (cong (At.eval (pt (Maps D)) a))
          (sym (lUnit (Target.loop R.null L.null (pt (Maps D)))))
        ∙ sym (At.square (pt (Maps D)) a)

      normal : (u : D →∙ W) (a : typ A) →
        cong (At.eval u a) (Swap.loop rev u) ≡ cong (At.eval u a) (Target.loop R.null L.null u)
      normal u a = cong-∙ (At.eval u a) (Swap.travel rev u) (sym (Swap.travel rev (pt (Maps D))))
        ∙ cong₂ _∙_ (cong (cong (At.eval u a)) (sym (lUnit (Target.loop R.null L.null u)))) (cong sym (at-base a))
        ∙ sym (rUnit _)

      match : (u : D →∙ W) (x : Susp (typ A)) →
        fst u (fst (Source.representative p q) x) ≡ fst (fst (Swap.transpose rev) u) x
      match u north = snd u
      match u south = snd u
      match u (merid a i) j = sq j i
        where
        sq : Square (cong (fst u) (Source.loop p q a)) (sym (cong (At.eval u a) (Swap.loop rev u)))
               (snd u) (snd u)
        sq = subst (λ w → Square (cong (fst u) (Source.loop p q a)) w (snd u) (snd u))
          (sym (cong sym (normal u a))) (λ j i → At.square u a j (~ i))

      pointwise : (u : D →∙ W) → u ∘∙ Source.representative p q ≡ fst (Swap.transpose rev) u
      pointwise u = ΣPathP (funExt (match u) , sym (lUnit (snd u)) ◁ (λ i j → snd u (i ∨ j)))

    abstract
      reversal : pre (Source.representative p q) ≡ Swap.transpose rev
      reversal = →∙Homogeneous≡ (homogeneous A) (funExt pointwise)

  -- Homogeneity lets us use the standard basepoint paths on all three
  -- arrows. It is automatic when A and B are suspensions.
  module Standard (homB : isHomogeneous (Maps B)) (homA : isHomogeneous (Maps A)) where
    module Target = Toda.Bracket (pre h) (pre g) (pre f)
    value = ST.map (pre {A = Susp∙ (typ A)} {B = D})

    abstract
      witness : (p : Source.LeftNull) (q : Source.RightNull) →
        Target.Member (fst (With.reversed p q))
      witness p q = subst2 (λ v w → Toda.Bracket.Member v w (pre f) (fst (With.reversed p q)))
        (→∙Homogeneous≡ {f∙ = With.h* p q} {g∙ = pre h} homA refl)
        (→∙Homogeneous≡ {f∙ = With.g* p q} {g∙ = pre g} homB refl)
        (snd (With.reversed p q))

      member : (x : Source.Classes) → Source.Member x →
        T.∥ Σ[ y ∈ Target.Classes ] (Target.Member y × (value x ≡ Swap.classes y)) ∥₁
      member x = T.map λ { ((p , q) , path) → fst (With.reversed p q) , witness p q ,
        cong value (sym path) ∙ cong ∣_∣₂ (With.reversal p q) }

    module Test {K : Pointed₀} (k : K →∙ Maps D) where
      module P = Natural.Pre (pre h) (pre g) (pre f) k
      module Out = Exchange K A W
      module R = Restrict {A = A} {W = W} k
      module Result = P.Target

      image : Source.Classes → ST.∥ Out.Range ∥₂
      image x = ST.map (_∘∙ k) (value x)

      private
        abstract
          restrict : (y : Target.Classes) →
            ST.map (_∘∙ k) (Swap.classes y) ≡ Out.classes (P.class-map y)
          restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ t → cong ∣_∣₂ (sym (R.natural t))

      abstract
        member-at : (x : Source.Classes) → Source.Member x →
          T.∥ Σ[ y ∈ Result.Classes ] (Result.Member y × (image x ≡ Out.classes y)) ∥₁
        member-at x m = T.map (λ { (y , n , eq) → P.class-map y , P.member y n ,
          cong (ST.map (_∘∙ k)) eq ∙ restrict y }) (member x m)

      -- To compare with a specified reversed bracket on smaller spaces,
      -- place the latter above the dual triple in a commuting diagram.
      module Realization {L M N : Pointed₀}
        (z : M →∙ N) (w : L →∙ M) (v : K →∙ L)
        (s : L →∙ Maps C) (t : M →∙ Maps B) (u : N →∙ Maps A) where
        module Diagram = Lift.Diagram (pre h) (pre g) (pre f ∘∙ k) z w v s t u
        module Opposite = Diagram.Above

        evaluate : Opposite.Classes → ST.∥ Out.Range ∥₂
        evaluate y = Out.classes (ST.map (u ∘∙_) y)

        abstract
          reverse : ∣ pre f ∘∙ k ∣₂ ≡ ∣ s ∘∙ v ∣₂ →
            ∣ pre g ∘∙ s ∣₂ ≡ ∣ t ∘∙ w ∣₂ → ∣ pre h ∘∙ t ∣₂ ≡ ∣ u ∘∙ z ∣₂ →
            Lift.LiftsNull K t → Lift.LiftsNull L u →
            (x : Source.Classes) → Source.Member x →
            T.∥ Σ[ y ∈ Opposite.Classes ] (Opposite.Member y × (image x ≡ evaluate y)) ∥₁
          reverse a b c t-lifts u-lifts x m = T.rec T.squash₁
            (λ { (r , n , eq) → T.map
              (λ { (y , p , q) → y , p , eq ∙ cong Out.classes q })
              (Diagram.transfer a b c t-lifts u-lifts r n) }) (member-at x m)
