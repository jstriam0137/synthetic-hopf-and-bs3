{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadBracketCriterion where

-- Detect a suspended bracket whose right product is a Whitehead
-- square. The test only needs the self-join of the desuspended
-- left map and injectivity of the rim in the required degree.

open import Cubical.Foundations.Pointed

private module MeridianCriterion where
  -- A nonspherical right track obstructs desuspension of the bracket
  -- when the left track descends and the fibre is connected.

  open import Cubical.Foundations.GroupoidLaws

  private module MeridianBracket where
    -- For a suspended triple the left nullhomotopy may descend
    -- even when the right one does not. Its right track is then
    -- exactly the discrepancy measured in the meridian fibre.

    open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)

    private module SuspensionCorners where
      open import Cubical.Foundations.Prelude hiding (lift)
      open import Cubical.Foundations.Path using (flipSquare≡cong-sym)
      open import Cubical.Data.Sigma using (ΣPathP)

      -- The boundary of a meridian need not be constant. Contract it
      -- before transposing the square.
      module SquareAt {Y : Type₀} (x : Y) where
        left : {y : Y} (r : x ≡ y) → r ≡ r → I → x ≡ x
        left r p t = sym (λ i → r (t ∧ ~ i)) ∙ (λ i → p i t) ∙ (λ i → r (t ∧ ~ i))

        right : {y : Y} (r : x ≡ y) → r ≡ r → I → x ≡ x
        right r p t = sym (p t ∙ sym r)

        base : (z : x ≡ x) → refl ∙ z ∙ refl ≡ z
        base z = sym (lUnit (z ∙ refl)) ∙ sym (rUnit z)

        corner : refl ∙ refl ∙ refl ≡ sym (refl {x = x} ∙ refl)
        corner = base refl ∙ refl ∙ cong sym (rUnit refl)

        start end : {y : Y} (r : x ≡ y) → Type₀
        start r = left r refl i0 ≡ right r refl i0
        end r = left r refl i1 ≡ right r refl i1
        a : {y : Y} (r : x ≡ y) → start r
        a = J (λ y r → start r) corner
        b : {y : Y} (r : x ≡ y) → end r
        b = J (λ y r → end r) corner

        abstract
          transpose : {y : Y} (r : x ≡ y) (p : r ≡ r) →
            PathP (λ t → left r p t ≡ right r p t) (a r) (b r)
          transpose = J (λ y r → (p : r ≡ r) →
            PathP (λ t → left r p t ≡ right r p t) (a r) (b r)) at-refl
            where
            at-refl : (p : refl {x = x} ≡ refl) →
              PathP (λ t → left refl p t ≡ right refl p t) (a refl) (b refl)
            at-refl p = subst2 (PathP (λ t → left refl p t ≡ right refl p t))
              (sym (JRefl (λ y r → start r) corner))
              (sym (JRefl (λ y r → end r) corner)) sq
              where
              sq : PathP (λ t → left refl p t ≡ right refl p t) corner corner
              sq t = base (λ i → p i t) ∙ (λ i → flipSquare≡cong-sym p i t) ∙ cong sym (rUnit (p t))

      module Ends {X Y : Pointed₀} (f : X →∙ Y) where
        join : (t : Susp (typ X)) → suspFun (λ _ → pt Y) t ≡ north
        join north = refl
        join south = sym (merid (pt Y))
        join (merid z t) i = merid (pt Y) (t ∧ ~ i)

        cone : suspFun∙ (λ (_ : typ X) → pt Y) ≡ const∙ (Susp∙ (typ X)) (Susp∙ (typ Y))
        cone = ΣPathP (funExt join , refl)

      expand : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) →
        suspFun∙ (fst f) ∘∙ suspFun∙ (fst g) ≡ suspFun∙ (fst (f ∘∙ g))
      expand f g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) ,
        sym (rUnit refl))

    open import Cubical.Foundations.Prelude
    open SuspensionCorners using (module SquareAt)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import HigherStems.Toda as Toda
    import MeridianFibre

    module Null {A B C : Type₀} (f : B → C) (g : A → B) (c : C)
      (p : (a : A) → merid (f (g a)) ≡ merid c) where

      move : (s : Susp A) → suspFun f (suspFun g s) ≡ suspFun (λ _ → c) s
      move north = refl
      move south = refl
      move (merid a t) i = p a i t

      end : (s : Susp A) → suspFun (λ _ → c) s ≡ north
      end north = refl
      end south = sym (merid c)
      end (merid a t) j = merid c (t ∧ ~ j)

      path : suspFun∙ f ∘∙ suspFun∙ g ≡ const∙ (Susp∙ A) (Susp∙ C)
      path i .fst s = (move s ∙ end s) i
      path i .snd j = (refl {x = north {A = C}} ∙ refl) (i ∨ j)

    module Triple {A B C D : Type₀} (f : C → D) (g : B → C) (h : A → B)
      (c : C) (p : (b : B) → f (g b) ≡ f c)
      (q : (a : A) → merid (g (h a)) ≡ merid c) where

      d = f c
      r = merid d
      module Br = Toda.Bracket (suspFun∙ f) (suspFun∙ g) (suspFun∙ h)
      module Left = Null f g d (λ b → cong merid (p b))
      module Right = Null g h c q
      module M = MeridianFibre.At (D , d)
      module Trace = M.Across (λ a → f (g (h a))) (λ a → p (h a))
        (λ a → cong (cong (suspFun f)) (q a))

      value = Br.representative Left.path Right.path
      marked : Br.Member ST.∣ value ∣₂
      marked = T.∣ (Left.path , Right.path) , refl ∣₁

      private
        module S = SquareAt (north {A = D})
        L R : Susp A → north {A = D} ≡ north
        L north = S.left r refl i0
        L south = S.left r refl i1
        L (merid a t) = S.left r (Trace.face a) t
        R z = sym (Trace.W z ∙ sym r)

        abstract
          normalize : {U : Type₀} {u v : U} (k : U → Susp D)
            (z : k v ≡ north) (l : u ≡ v) (b : u ≡ v) →
            sym (cong k l ∙ z) ∙ cong k b ∙ z ≡ sym z ∙ cong k (sym l ∙ b) ∙ z
          normalize k z l b = cong (_∙ (cong k b ∙ z)) (symDistr _ _)
            ∙ sym (assoc _ _ _) ∙ cong (sym z ∙_) (assoc _ _ _ ∙ cong (_∙ z) (sym (cong-∙ k (sym l) b)))

          before : (s : Susp A) → Br.loop Left.path Right.path s ≡
            sym (Left.move (suspFun h s) ∙ Left.end (suspFun h s)) ∙
              cong (suspFun f) (Right.move s) ∙ cong (suspFun f) (Right.end s)
          before s = cong (sym (Left.move (suspFun h s) ∙ Left.end (suspFun h s)) ∙_)
            (sym (rUnit _) ∙ cong-∙ (suspFun f) (Right.move s) (Right.end s))

          first : (s : Susp A) → Br.loop Left.path Right.path s ≡ L s
          first north = before north ∙ normalize (λ (_ : M.M) → north) refl (refl {x = r}) refl
          first south = before south ∙ normalize (λ (_ : M.M) → south) (sym r) (refl {x = r}) refl
          first (merid a t) = before (merid a t) ∙ normalize (λ (z : M.M) → z t)
            (λ j → r (t ∧ ~ j)) (cong merid (p (h a))) (cong (cong (suspFun f)) (q a))

          second : (s : Susp A) → L s ≡ R s
          second north = S.a r
          second south = S.b r
          second (merid a t) = S.transpose r (Trace.face a) t

      abstract
        reversed : (s : Susp A) → cong (fst value) (merid s) ≡ sym (Trace.W s ∙ sym r)
        reversed s = first s ∙ second s

  private module MeridianImage where
    -- A suspension-valued loop of meridians in the suspension
    -- image has a lift of its meridians up to homotopy.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid; Susp∙)
    open import Cubical.Homotopy.Loopspace using (Ω→)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (isInIm; IsGroupHom)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    import MeridianFibre
    open ST using (∣_∣₂)

    module At (n : ℕ) (D : Pointed₀) where
      open MeridianFibre.At D
      m = suc n
      X = S₊∙ (suc m)
      Z = S₊∙ (suc (suc m))
      B = Susp∙ Y
      E = suspMapπ'Hom {A = D} m
      H = π'Gr (suc m) B
      module G = GroupStr (snd H)

      private
        abstract
          recover : (p : M) → (p ∙ sym r) ∙ r ≡ p
          recover p = sym (assoc _ _ _) ∙ cong (p ∙_) (lCancel r) ∙ sym (rUnit p)

      module Given (W : typ X → M) (at-point : W north ≡ r) where
        up : Z →∙ B
        up .fst north = north
        up .fst south = north
        up .fst (merid x i) = (W x ∙ sym r) i
        up .snd = refl

        Lifted = Σ[ t ∈ (X →∙ D) ] ((x : typ X) → merid (fst t x) ≡ W x)

        private
          abstract
            compare : (t : X →∙ D) → suspMap m t ≡ up → (x : typ X) → merid (fst t x) ≡ W x
            compare t p x = sym (recover (merid (fst t x))) ∙ cong (_∙ r)
              (read t x ∙ cong (λ z → fst (Ω→ z) (merid x ∙ sym (merid north))) p ∙ sym (target x))
              ∙ recover (W x)
              where
              read : (u : X →∙ D) (s : typ X) → (merid (fst u s) ∙ sym r) ≡
                fst (Ω→ (suspMap m u)) (merid s ∙ sym (merid north))
              read u s = rUnit _ ∙ cong ((merid (fst u s) ∙ sym r) ∙_)
                (sym (cong sym (cong (λ y → merid y ∙ sym r) (snd u) ∙ rCancel r)))
                ∙ sym (cong-∙ (fst (suspMap m u)) (merid s) (sym (merid north)))
                ∙ rUnit _
              target : (s : typ X) → (W s ∙ sym r) ≡ fst (Ω→ up) (merid s ∙ sym (merid north))
              target s = rUnit _ ∙ cong ((W s ∙ sym r) ∙_)
                (sym (cong sym (cong (_∙ sym r) at-point ∙ rCancel r)))
                ∙ sym (cong-∙ (fst up) (merid s) (sym (merid north))) ∙ rUnit _

            pick : (v : fst (π'Gr m D)) → fst E v ≡ ∣ up ∣₂ → T.∥ Lifted ∥₁
            pick = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁)))
              λ t p → T.map (λ e → t , compare t e) (Iso.fun ST.PathIdTrunc₀Iso p)

        abstract
          obtain : isInIm E (G.inv ∣ up ∣₂) → T.∥ Lifted ∥₁
          obtain = T.rec T.squash₁ (λ { (v , t) → pick (GroupStr.inv (snd (π'Gr m D)) v)
            (IsGroupHom.presinv (snd E) v ∙ cong G.inv t ∙ GroupTheory.invInv H ∣ up ∣₂) })

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid; Susp)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (-Π)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import MeridianFibre using (Constant)

  open ST using (∣_∣₂)

  module At {n : ℕ} {B C D : Type₀} (f : C → D) (g : B → C) (h : S₊ (suc n) → B)
    (c : C) (p : (b : B) → f (g b) ≡ f c)
    (q : (a : S₊ (suc n)) → merid (g (h a)) ≡ merid c) where
    open MeridianBracket.Triple f g h c p q public
    module A = MeridianImage.At n (D , d)
    module I₀ = A.Given Trace.W refl
    open I₀ using (up)

    private
      abstract
        adjust : (x : typ A.X) →
          sym (cong (fst up) (merid x)) ≡
            sym (cong (fst up) (merid x ∙ sym (merid north)))
        adjust x = cong sym (rUnit _ ∙ cong (cong (fst up) (merid x) ∙_) (sym (cong sym (rCancel r)))
          ∙ sym (cong-∙ (fst up) (merid x) (sym (merid north))))

        eq : (x : typ A.Z) → fst value x ≡ fst (-Π up) x
        eq north = refl
        eq south = refl
        eq (merid x i) j = (reversed x ∙ adjust x) j i

    abstract
      representative : value ≡ -Π up
      representative = ΣPathP (funExt eq , refl)

      obstruction : ((v : typ M.F) → T.∥ pt M.F ≡ v ∥₁) →
        ¬ Constant Trace.line → ¬ isInIm A.E ∣ value ∣₂
      obstruction connected live image = T.rec Empty.isProp⊥ (λ { (t , e) →
        T.rec Empty.isProp⊥ (λ k → live (Trace.collapses (fst t) e k))
          (connected (fst t north , e north)) })
        (I₀.obtain (subst (isInIm A.E) (cong ∣_∣₂ representative) image))

private module ReversedJoinTest where
  -- For nullity the output coordinates of the smash need only
  -- define a map. Reading them in reverse order absorbs the exchange
  -- sign, without any appeal to a choice of sphere equivalences.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
  open import Cubical.HITs.Sn.Multiplication using (sphere→Join; join→Sphere; IsoSphereJoin; _⌣S_)
  open import Cubical.HITs.Susp using (north; suspFun; suspFun∙)
  open import Cubical.HITs.Join using (join; inl; inr; push)
  open import SuspensionSmash using (loop-map)
  open import MeridianFibre using (Constant)
  import MeridianWhitehead

  module At {m n : ℕ} (f : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    s = suc m
    t = suc n
    module N = MeridianWhitehead.Natural {X = S₊∙ s} (fst f)
    X = S₊∙ (suc (s + s))
    Y = S₊∙ (suc (t + t))

    through : X →∙ Y
    through = join→Sphere t t ∘ N.both ∘ sphere→Join s s , refl

    private
      out : join (S₊ t) (S₊ t) → typ Y
      out (inl x) = north
      out (inr y) = north
      out (push x y i) = σS (y ⌣S x) i

    module Given (w : S₊∙ (s + s) →∙ S₊∙ (t + t))
      (eval : (x y : S₊ s) → fst w (x ⌣S y) ≡ fst f y ⌣S fst f x) where
      private
        abstract
          square : (z : join (S₊ s) (S₊ s)) →
            suspFun (fst w) (join→Sphere s s z) ≡ out (N.both z)
          square (inl x) = refl
          square (inr y) = refl
          square (push x y i) j = (loop-map w (x ⌣S y) ∙ cong σS (eval x y)) j i

          read : (z : typ X) → suspFun (fst w) z ≡ out (sphere→Join t t (fst through z))
          read z = cong (suspFun (fst w)) (sym (Iso.sec (IsoSphereJoin s s) z))
            ∙ square (sphere→Join s s z)
            ∙ cong out (sym (Iso.ret (IsoSphereJoin t t) (N.both (sphere→Join s s z))))

      abstract
        reflects : through ≡ const∙ X Y → suspFun∙ (fst w) ≡ const∙ X Y
        reflects p = constantPointed≡ (suspFun∙ (fst w)) (funExt λ z → read z
          ∙ cong (out ∘ sphere→Join t t) (λ i → fst (p i) z))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.Join
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join; IsoSphereJoin)
open import Cubical.HITs.Susp using (north; merid; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isInIm)
open import MeridianFibre using (Constant)
import MeridianWhitehead
import MeridianRim

import HigherStems.Toda as Toda
open ST using (∣_∣₂)

module At {i j : ℕ} (f : S₊∙ (suc (suc i)) →∙ S₊∙ (suc (suc j))) where
  module A = MeridianRim.At i
  module B = MeridianRim.At j
  module J = ReversedJoinTest.At f
  module N = J.N
  m = A.m
  n = B.m
  k = A.k
  X = S₊∙ (suc k)
  u = suspFun (fst f)
  E = suspMapπ'Hom {A = B.A.J.X} (suc k)
  Test = isInjective (π'∘∙Hom k B.u)
  Live = ¬ (∣ J.through ∣₂ ≡ 1π' (suc k))

  private
    abstract
      natural : (z : typ X) → N.image (fst A.u z) ≡ fst B.u (fst J.through z)
      natural z = N.natural x
        ∙ cong (λ y → MeridianWhitehead.At.rim (S₊ n , y) (N.both x)) (snd f)
        ∙ cong B.B.rim (sym (Iso.ret (IsoSphereJoin n n) (N.both x)))
        where
        x : Cubical.HITs.Join.join (S₊ m) (S₊ m)
        x = sphere→Join m m z

      free : Test → Live → ¬ Constant (λ z → N.image (fst A.u z))
      free mono nz (c , h) = nz (mono ∣ J.through ∣₂
        (cong ∣_∣₂ (constantPointed≡ v
          (funExt λ z → sym (natural z) ∙ h z ∙ sym (h (pt X)) ∙ natural (pt X) ∙ snd v))))
        where
        v : X →∙ B.A.P.F
        v = B.u ∘∙ J.through

      match : (z : typ X) → fst A.W z ≡ fst (fst A.u z)
      match z = A.projection z

  module For {V : Type₀} (g : V → typ A.A.J.X) (h : typ X → V) where
    module Br = Toda.Bracket (suspFun∙ u) (suspFun∙ g) (suspFun∙ h)
    Witness = T.∥ Σ[ x ∈ Br.Classes ] Br.Member x × (¬ isInIm E x) ∥₁

    module Given (p : (b : V) → u (g b) ≡ north) (r : (z : typ X) → g (h z) ≡ fst A.W z) where
      private
        t : (z : typ X) → g (h z) ≡ fst (fst A.u z)
        t z = r z ∙ match z
        q : (z : typ X) → merid (g (h z)) ≡ merid north
        q z = cong merid (t z) ∙ snd (fst A.u z)

        module C = MeridianCriterion.At u g h north p q

        abstract
          lift-path : (z : typ X) → (g (h z) , q z) ≡ fst A.u z
          lift-path z = ΣPathP (t z , λ i → (λ j → merid (t z (i ∨ j))) ∙ snd (fst A.u z))
            ∙ cong (fst (fst A.u z) ,_) (sym (lUnit (snd (fst A.u z))))

          live : Test → Live → ¬ Constant C.Trace.line
          live mono nz (c , h) = free mono nz
            (c , λ z → cong N.image (sym (lift-path z)) ∙ h z)

      abstract
        detect : Test → Live → Witness
        detect mono nz = T.∣ ∣ C.value ∣₂ , C.marked , C.obstruction B.A.based (live mono nz) ∣₁
