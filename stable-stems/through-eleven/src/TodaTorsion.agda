{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaTorsion where

-- For a spherical triple, killing the last map sends every bracket
-- value into the image of the first map. A period of that first map
-- then kills the image whenever all its arguments desuspend.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInIm; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle as Shuffle
import TodaCoset

-- The image of a cyclic group is parametrized by the powers of its
-- generator reduced modulo any known period ≥ 2 in the target.
module CyclicImage {A B : Group₀} (f : GroupHom A B) (x : fst A)
  (generates : (v : fst A) → Σ[ n ∈ ℕ ] pos n ℤ[ A ]· x ≡ v)
  (d : ℕ) (period : pos (suc (suc d)) ℤ[ B ]· fst f x ≡ GroupStr.1g (snd B)) where
  private
    N = suc (suc d)
    module M = GroupStr (snd B)
  open Generated B (fst f x) (suc d) period public using (map; hom)

  abstract
    index : (v : fst A) → Σ[ i ∈ Fin N ] map i ≡ fst f v
    index v = pos n ℤ[ ℤGroup/ N ]· (1 , tt) ,
      homPresℤ· hom (1 , tt) (pos n)
      ∙ cong (pos n ℤ[ B ]·_) (M.·IdR (fst f x))
      ∙ sym (homPresℤ· f x (pos n)) ∙ cong (fst f) (snd (generates v))
      where
      n : ℕ
      n = fst (generates v)

    preimage : (i : Fin N) → Σ[ v ∈ fst A ] fst f v ≡ map i
    preimage i = pos (fst i) ℤ[ A ]· x , homPresℤ· f x (pos (fst i))

    vanish : fst f x ≡ M.1g → (v : fst A) → fst f v ≡ M.1g
    vanish p v = let i = fst (index v) in sym (snd (index v))
      ∙ cong (pos (fst i) ℤ[ B ]·_) p ∙ rUnitℤ· B (pos (fst i))

module For {m n d : ℕ} {D : Pointed₀}
  (f : S₊∙ (suc (suc d)) →∙ D)
  (g : S₊∙ (suc n) →∙ S₊∙ (suc (suc d)))
  (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  module C = TodaCoset.For f g h
  open C using (G; L; R; pre; post)
  open C.B.K using (Member; Candidate)
  private
    open IsGroupHom
    module M = GroupStr (snd G)
    module N = GroupStr (snd R)

  First : ℕ → Type₀
  First a = pos a ℤ[ π'Gr (suc d) D ]· ∣ f ∣₂ ≡ 1π' (suc (suc d))

  Last : ℕ → Type₀
  Last b = pos b ℤ[ π'Gr m (S₊∙ (suc n)) ]· ∣ h ∣₂ ≡ 1π' (suc m)

  suspension = suspMapπ'Hom {A = S₊∙ (suc d)} m

  abstract
    right-period : (b : ℕ) → Last b → (v : fst L) →
      pos b ℤ[ G ]· fst pre v ≡ M.1g
    right-period b bh = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
      sym (homPresℤ· (π'∘∙Hom (suc m) v) ∣ suspMap m h ∣₂ (pos b))
      ∙ cong (fst (π'∘∙Hom (suc m) v))
        (sym (homPresℤ· (suspMapπ'Hom m) ∣ h ∣₂ (pos b))
          ∙ cong (fst (suspMapπ'Hom m)) bh ∙ pres1 (snd (suspMapπ'Hom m)))
      ∙ pres1 (snd (π'∘∙Hom (suc m) v))

    left-period : isSurjective suspension → (a : ℕ) → First a → (u : fst R) →
      pos a ℤ[ G ]· fst post u ≡ M.1g
    left-period onto a af u = T.rec (M.is-set _ _)
      (λ { (v , e) → cong (λ z → pos a ℤ[ G ]· fst post z) (sym e) ∙ step v }) (onto u)
      where
      step : (v : π' (suc m) (S₊∙ (suc d))) →
        pos a ℤ[ G ]· fst post (fst suspension v) ≡ M.1g
      step = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        sym (homPresℤ· (Pre.With.At.by v D) ∣ f ∣₂ (pos a))
        ∙ cong (fst (Pre.With.At.by v D)) af ∙ pres1 (snd (Pre.With.At.by v D))

  -- In the bracket ⟨f,g,h⟩ append degree b and shuffle once.
  -- This keeps the nullhomotopy of gh fixed across the two triples.
  module Shift (conn : isConnected 3 (typ D)) (b : ℕ) (bh : Last b) where
    private
      last = degree m b
      module J = Shuffle.At f g h last
      extra : T.∥ J.R.Right ∥₁
      extra = Iso.fun ST.PathIdTrunc₀Iso (source-degree m b h ∙ bh)

    abstract
      factor : (x : fst G) → Member x → isInIm post (pos b ℤ[ G ]· x)
      factor x hx = T.map2 witness (subst (λ z → z) (sym (C.B.agree x)) hx) extra
        where
        witness : (Σ[ p ∈ J.L.Left ] Σ[ q ∈ J.L.Right ] J.L.value p q ≡ x)
          → J.R.Right → Σ[ u ∈ fst R ] fst post u ≡ pos b ℤ[ G ]· x
        witness (p , q , path) r = N.inv (J.R.value q r) ,
          presinv (snd post) (J.R.value q r) ∙ sym (J.With.shuffle p q r conn)
          ∙ suspended-source-degree m b (J.L.extension p ∘∙ J.L.coextension q)
          ∙ cong (pos b ℤ[ G ]·_) path

      bound : isSurjective suspension → (a : ℕ) → First a → (x : fst G) → Member x →
        pos (a · b) ℤ[ G ]· x ≡ M.1g
      bound onto a af x hx = multiply G x a b ∙ T.rec (M.is-set _ _)
        (λ { (u , path) → cong (pos a ℤ[ G ]·_) (sym path) ∙ left-period onto a af u })
        (factor x hx)

  -- A common period of the outer maps erases both indeterminacies.
  module Common (onto : isSurjective suspension) (a : ℕ) (af : First a) (ah : Last a) where
    private
      scale = Torsion.scale G (π'-comm m {A = D}) a
      module Read = C.Read scale (right-period a ah) (left-period onto a af)

    multiple : T.∥ Candidate ∥₁ → fst G
    multiple = Read.value

    computes : (exists : T.∥ Candidate ∥₁) (c : Candidate) →
      multiple exists ≡ pos a ℤ[ G ]· fst c
    computes = Read.computes

  -- If both translation groups are cyclic, only powers of the two
  -- marked products are needed. The coefficients range over the
  -- respective periods, even if the original groups are much larger.
  module Coordinates
    (x : fst L) (y : fst R)
    (genL : (v : fst L) → Σ[ i ∈ ℕ ] pos i ℤ[ L ]· x ≡ v)
    (genR : (v : fst R) → Σ[ j ∈ ℕ ] pos j ℤ[ R ]· y ≡ v)
    (a b : ℕ)
    (px : pos (suc (suc a)) ℤ[ G ]· fst pre x ≡ M.1g)
    (py : pos (suc (suc b)) ℤ[ G ]· fst post y ≡ M.1g) where
    module A = CyclicImage pre x genL a px
    module B = CyclicImage post y genR b py
    private
      I₁ = Fin (suc (suc a))
      I₂ = Fin (suc (suc b))

    translate : Candidate → I₁ → I₂ → fst G
    translate c i j = A.map i M.· (fst c M.· B.map j)

    Orbit : Candidate → fst G → Type₀
    Orbit c v = T.∥ Σ[ i ∈ I₁ ] Σ[ j ∈ I₂ ] translate c i j ≡ v ∥₁

    abstract
      exact : (c : Candidate) (v : fst G) → Member v ≡ Orbit c v
      exact c v = C.coset c v ∙ hPropExt T.squash₁ T.squash₁
        (T.map λ { (l , r , p) → fst (A.index l) , fst (B.index r) ,
          cong₂ combine (snd (A.index l)) (snd (B.index r)) ∙ p })
        (T.map λ { (i , j , p) → fst (A.preimage i) , fst (B.preimage j) ,
          cong₂ combine (snd (A.preimage i)) (snd (B.preimage j)) ∙ p })
        where
        combine : fst G → fst G → fst G
        combine u w = u M.· (fst c M.· w)

    module Singleton (l : fst pre x ≡ M.1g) (r : fst post y ≡ M.1g) where
      private module Read = C.Read idGroupHom (A.vanish l) (B.vanish r)

      unique : isProp Candidate
      unique = C.B.K.candidate-is-prop λ u v →
        Read.independent (C.B.K.from-choices u) (C.B.K.from-choices v)

      canonical : T.∥ Candidate ∥₁ → Candidate
      canonical = T.rec unique (λ c → c)

    -- Conversely, uniqueness forces both translations to vanish.
    abstract
      singleton-criterion : T.∥ Candidate ∥₁ →
        isProp Candidate ≡ ((fst pre x ≡ M.1g) × (fst post y ≡ M.1g))
      singleton-criterion h = hPropExt isPropIsProp prop
        (λ u → T.rec prop (necessary u) h) (λ { (l , r) → Singleton.unique l r })
        where
        prop : isProp ((fst pre x ≡ M.1g) × (fst post y ≡ M.1g))
        prop = isProp× (M.is-set _ _) (M.is-set _ _)

        necessary : isProp Candidate → Candidate →
          (fst pre x ≡ M.1g) × (fst post y ≡ M.1g)
        necessary u c = GroupTheory.1gUniqueL G (fst c)
            (cong (fst pre x M.·_) (sym (M.·IdR (fst c))
              ∙ cong (fst c M.·_) (sym (pres1 (snd post))))
            ∙ fixed x (GroupStr.1g (snd R)))
          , GroupTheory.1gUniqueR G (fst c)
            (sym (M.·IdL _) ∙ cong (M._· (fst c M.· fst post y)) (sym (pres1 (snd pre)))
            ∙ fixed (GroupStr.1g (snd L)) y)
          where
          fixed : (l : fst L) (r : fst R) → C.sum (fst c) l r ≡ fst c
          fixed l r = cong fst (u (_ , C.translate c l r) c)
